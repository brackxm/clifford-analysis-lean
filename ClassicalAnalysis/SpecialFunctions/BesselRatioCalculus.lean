/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselRatioProfileCalculus
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The calculus of the Bessel ratio `J̃_μ` and of the profiles `H^n_ν`

Clifford-free.  [DBDS11, §4.1].  For the Bessel ratio `J̃_μ(√q) = 2^{−μ} Λ_μ(q)` (`besselRatio`) and
the profiles `H^n_ν(s, q)` (`besselRatioProfile`) of
`ClassicalAnalysis/SpecialFunctions/BesselRatioProfile.lean`:

* `hasDerivAt_besselRatio_div_two` — `∂_q J̃_μ = −J̃_{μ+1}/2`, i.e. `(d/dt) J̃_μ(t) = −t
J̃_{μ+1}(t)`;
  `besselRatio_recurrence` — `J̃_μ = 2(μ + 1) J̃_{μ+1} − q J̃_{μ+2}`, the Bessel identity (2.4);
  `besselRatio_zero` — `J̃_μ(0) = 2^{−μ}/Γ(μ + 1)`.
* `besselRatioProfile_neg` — `H^n_ν(−s, q) = (−1)ⁿ H^n_ν(s, q)`;
  `hasDerivAt_besselRatioProfile_q_div_two` — `∂_q H^n_ν = −H^n_{ν+1}/2`;
  `hasFDerivAt_besselRatioProfile` — both at once, on `(q, s)`;
  `besselRatioProfile_recurrence` — `2(ν + 1) H^n_{ν+1} − q H^n_{ν+2} = H^n_ν + n(n − 1) H^{n−2}_ν`.
* `abs_besselRatio_le`, `sqrt_mul_abs_besselRatio_le` — `|J̃_μ| ≤ 2^{−μ}/Γ(μ + 1)` for `μ ≥ −1/2`
  and `t |J̃_μ(t)| ≤ 2^{2−μ}/Γ(μ)` for `μ ≥ 1/2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset
open scoped Nat

namespace ClassicalAnalysis

/-! ## The Bessel ratio -/

/-- **`∂_q J̃_μ(√q) = −J̃_{μ+1}(√q)/2`** for `μ > −1`. -/
theorem hasDerivAt_besselRatio_div_two {μ : ℝ} (hμ : -1 < μ) (q : ℝ) :
    HasDerivAt (besselRatio μ) (-(besselRatio (μ + 1) q / 2)) q := by
  have h := (hasDerivAt_normalizedBessel hμ q).const_mul ((2 : ℝ) ^ (-μ))
  have e : (2 : ℝ) ^ (-(μ + 1)) = (2 : ℝ) ^ (-μ) / 2 := by
    rw [show -(μ + 1) = -μ + -1 by ring, rpow_add two_pos, rpow_neg_one]; ring
  show HasDerivAt (fun q => (2 : ℝ) ^ (-μ) * normalizedBessel μ q) _ q
  convert h using 1
  rw [besselRatio, e]; ring

theorem differentiable_besselRatio {μ : ℝ} (hμ : -1 < μ) : Differentiable ℝ (besselRatio μ) :=
  fun q => (hasDerivAt_besselRatio_div_two hμ q).differentiableAt

/-- **The Bessel identity** `J̃_μ = 2(μ + 1) J̃_{μ+1} − q J̃_{μ+2}` for `μ > −1` [DBDS11, (2.4)]. -/
theorem besselRatio_recurrence {μ : ℝ} (hμ : -1 < μ) (q : ℝ) :
    besselRatio μ q = 2 * (μ + 1) * besselRatio (μ + 1) q - q * besselRatio (μ + 2) q := by
  have h := normalizedBessel_recurrence hμ q
  have e1 : (2 : ℝ) ^ (-(μ + 1)) = (2 : ℝ) ^ (-μ) / 2 := by
    rw [show -(μ + 1) = -μ + -1 by ring, rpow_add two_pos, rpow_neg_one]; ring
  have e2 : (2 : ℝ) ^ (-(μ + 2)) = (2 : ℝ) ^ (-μ) / 4 := by
    have h4 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_two]; norm_num
    rw [show -(μ + 2) = -μ + -2 by ring, rpow_add two_pos, h4]
    ring
  simp only [besselRatio, e1, e2]
  rw [← h]; ring

/-- `J̃_μ(0) = 2^{−μ}/Γ(μ + 1)`. -/
theorem besselRatio_zero {μ : ℝ} (hμ : -1 < μ) :
    besselRatio μ 0 = (2 : ℝ) ^ (-μ) * (Gamma (μ + 1))⁻¹ := by
  rw [besselRatio, normalizedBessel_zero hμ]

theorem besselRatio_zero_pos {μ : ℝ} (hμ : -1 < μ) : 0 < besselRatio μ 0 := by
  rw [besselRatio_zero hμ]
  have := Gamma_pos_of_pos (by linarith : (0 : ℝ) < μ + 1)
  positivity

/-- `|J̃_μ| ≤ 2^{−μ}/Γ(μ + 1)` on `q ≥ 0`, `μ ≥ −1/2`. -/
theorem abs_besselRatio_le {μ : ℝ} (hμ : -1 / 2 ≤ μ) {q : ℝ} (hq : 0 ≤ q) :
    |besselRatio μ q| ≤ (2 : ℝ) ^ (-μ) * (Gamma (μ + 1))⁻¹ := by
  rw [besselRatio, abs_mul, abs_of_pos (rpow_pos_of_pos two_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_normalizedBessel_le_inv_gamma hμ hq)
    (rpow_pos_of_pos two_pos _).le

/-- `√q |J̃_μ(√q)| ≤ 2^{2−μ}/Γ(μ)` on `q ≥ 0`, `μ ≥ 1/2`. -/
theorem sqrt_mul_abs_besselRatio_le {μ : ℝ} (hμ : 1 / 2 ≤ μ) {q : ℝ} (hq : 0 ≤ q) :
    √q * |besselRatio μ q| ≤ (2 : ℝ) ^ (2 - μ) * (Gamma μ)⁻¹ := by
  have h := sqrt_mul_abs_gamma_mul_normalizedBessel_succ_le (ν := μ - 1) (by linarith) hq
  rw [show μ - 1 + 1 = μ by ring] at h
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < μ)
  rw [abs_mul, abs_of_pos hG] at h
  have h2 : (2 : ℝ) ^ (2 - μ) = 4 * (2 : ℝ) ^ (-μ) := by
    rw [show 2 - μ = -μ + 2 by ring, rpow_add two_pos, rpow_two]; ring
  rw [besselRatio, abs_mul, abs_of_pos (rpow_pos_of_pos two_pos _), h2]
  have hp := rpow_pos_of_pos two_pos (-μ)
  have : √q * |normalizedBessel μ q| ≤ 2 * (Gamma μ)⁻¹ := by
    rw [le_mul_inv_iff₀ hG]; linarith
  calc √q * ((2 : ℝ) ^ (-μ) * |normalizedBessel μ q|) = (2 : ℝ) ^ (-μ) * (√q * |normalizedBessel μ
      q|)
      := by ring
    _ ≤ (2 : ℝ) ^ (-μ) * (2 * (Gamma μ)⁻¹) := by gcongr
    _ ≤ 4 * (2 : ℝ) ^ (-μ) * (Gamma μ)⁻¹ := by
      have := inv_pos.2 hG
      nlinarith

/-! ## The profiles -/

/-- `H^n_ν(−s, q) = (−1)ⁿ H^n_ν(s, q)`. -/
theorem besselRatioProfile_neg (n : ℕ) (ν s q : ℝ) :
    besselRatioProfile n ν (-s) q = (-1) ^ n * besselRatioProfile n ν s q := by
  rw [besselRatioProfile, besselRatioProfile, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl' : 2 * l ≤ n := by have := mem_range.1 hl; omega
  have e : (-1 : ℝ) ^ n = (-1) ^ (n - 2 * l) := by
    conv_lhs => rw [show n = n - 2 * l + 2 * l by omega]
    rw [pow_add, pow_mul]; simp
  rw [neg_pow, e]; ring

/-- **`∂_q H^n_ν = −H^n_{ν+1}/2`** where every order `ν − ℓ`, `ℓ ≤ n/2`, exceeds `−1`. -/
theorem hasDerivAt_besselRatioProfile_q_div_two {n : ℕ} {ν : ℝ} (hν : ((n / 2 : ℕ) : ℝ) < ν + 1)
    (s q : ℝ) :
    HasDerivAt (fun q => besselRatioProfile n ν s q) (-(besselRatioProfile n (ν + 1) s q / 2)) q :=
        by
  unfold besselRatioProfile
  have h := HasDerivAt.sum (u := range (n / 2 + 1)) (fun l hl =>
    (hasDerivAt_besselRatio_div_two (μ := ν - l) (by
      have : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
      linarith) q).const_mul
      ((n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)) * s ^ (n - 2 * l)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  · rw [sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [show ν - l + 1 = ν + 1 - l by ring]; ring
  · simp [Finset.sum_apply]

/-- `F` with the partial derivatives `a = ∂_q F`, `b = ∂_s F` at `(q, s)` has the derivative
`a fst + b snd` there. -/
theorem hasFDerivAt_of_partials {F : ℝ × ℝ → ℝ} {q s a b : ℝ}
    (hF : DifferentiableAt ℝ F (q, s)) (ha : HasDerivAt (fun q => F (q, s)) a q)
    (hb : HasDerivAt (fun s => F (q, s)) b s) :
    HasFDerivAt F (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, s) := by
  have hD := hF.hasFDerivAt
  have h1 : HasDerivAt (fun q => F (q, s)) (fderiv ℝ F (q, s) (1, 0)) q := by
    have := hD.comp_hasDerivAt q (HasDerivAt.prodMk (hasDerivAt_id q) (hasDerivAt_const q s))
    exact this
  have h2 : HasDerivAt (fun s => F (q, s)) (fderiv ℝ F (q, s) (0, 1)) s := by
    have := hD.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_const s q) (hasDerivAt_id s))
    exact this
  convert hD using 1
  have e1 := ha.unique h1
  have e2 := hb.unique h2
  ext <;> simp [e1, e2]

/-- **`H^n_ν` on `(q, s)`**: the derivative `−H^n_{ν+1}/2 · dq + n H^{n−1}_ν · ds`. -/
theorem hasFDerivAt_besselRatioProfile {n : ℕ} {ν : ℝ} (hν : ((n / 2 : ℕ) : ℝ) < ν + 1)
    (q s : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => besselRatioProfile n ν z.2 z.1)
      ((-(besselRatioProfile n (ν + 1) s q / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((n : ℝ) * besselRatioProfile (n - 1) ν s q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, s) := by
  refine hasFDerivAt_of_partials ?_ (hasDerivAt_besselRatioProfile_q_div_two hν s q)
    (hasDerivAt_besselRatioProfile_s n ν q s)
  unfold besselRatioProfile
  refine DifferentiableAt.fun_sum fun l hl => ?_
  have hl' : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
  have hd := differentiable_besselRatio (μ := ν - l) (by linarith)
  fun_prop

/-- `c(n + 2, l + 1) · 2(l + 1) = (n + 2)(n + 1) c(n, l)` for `2l ≤ n`. -/
private theorem coeff_succ_succ_mul {n l : ℕ} (h : 2 * l ≤ n) :
    ((n + 2) ! : ℝ) / (2 ^ (l + 1) * ((l + 1) ! : ℝ) * ((n + 2 - 2 * (l + 1)) ! : ℝ)) *
        (2 * ((l + 1 : ℕ) : ℝ)) =
      ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
        ((n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ))) := by
  rw [show n + 2 - 2 * (l + 1) = n - 2 * l by omega, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `∑_ℓ c(n, ℓ) 2ℓ s^{n−2ℓ} J̃_{ν+1−ℓ} = n(n − 1) H^{n−2}_ν`. -/
private theorem sum_two_mul_coeff (n : ℕ) (ν s q : ℝ) :
    ∑ l ∈ range (n / 2 + 1), (n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)) *
        s ^ (n - 2 * l) * (2 * (l : ℝ) * besselRatio (ν + 1 - l) q) =
      (n : ℝ) * ((n : ℝ) - 1) * besselRatioProfile (n - 2) ν s q := by
  rw [sum_range_succ']
  simp only [CharP.cast_eq_zero, mul_zero, zero_mul, add_zero]
  rcases n with _ | _ | k
  · simp
  · simp
  rw [show (k + 2) / 2 = k / 2 + 1 by omega, show k + 2 - 2 = k by omega, besselRatioProfile,
    mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl' : 2 * l ≤ k := by have := mem_range.1 hl; omega
  have e := coeff_succ_succ_mul hl'
  rw [show k + 2 - 2 * (l + 1) = k - 2 * l by omega,
    show ν + 1 - ((l + 1 : ℕ) : ℝ) = ν - l by push_cast; ring]
  rw [show k + 2 - 2 * (l + 1) = k - 2 * l by omega] at e
  push_cast at e ⊢
  linear_combination (s ^ (k - 2 * l) * besselRatio (ν - l) q) * e

/-- **`2(ν + 1) H^n_{ν+1} − q H^n_{ν+2} = H^n_ν + n(n − 1) H^{n−2}_ν`**, the Bessel identity (2.4)
termwise. -/
theorem besselRatioProfile_recurrence {n : ℕ} {ν : ℝ} (hν : ((n / 2 : ℕ) : ℝ) < ν + 1)
    (s q : ℝ) :
    2 * (ν + 1) * besselRatioProfile n (ν + 1) s q - q * besselRatioProfile n (ν + 2) s q =
      besselRatioProfile n ν s q + (n : ℝ) * ((n : ℝ) - 1) * besselRatioProfile (n - 2) ν s q := by
  rw [← sum_two_mul_coeff]
  unfold besselRatioProfile
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl' : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
  have hr := besselRatio_recurrence (μ := ν - l) (by linarith) q
  rw [show ν - l + 1 = ν + 1 - l by ring, show ν - l + 2 = ν + 2 - l by ring] at hr
  linear_combination (-((n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)) * s ^ (n - 2 * l))) *
      hr

end ClassicalAnalysis
