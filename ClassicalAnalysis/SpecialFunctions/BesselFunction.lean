/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselProfile
public import ClassicalAnalysis.SpecialFunctions.EvenDimensionGammaProducts

/-!
# The Bessel function of the first kind

Clifford-free.  Mathlib has no Bessel functions; this file defines

  `J_ν(z) = ∑ₖ (−1)ᵏ/(k! Γ(k + ν + 1)) (z/2)^{2k+ν}`   (`besselJ`, meant for `z > 0`),

the Bessel function of [DDG23, Theorem 2.10, p. 7], [BDSVA, §4, p. 4] and [BDeSS10, p. 726], and
ties it to the normalized Bessel function `Λ_ν` of `ClassicalAnalysis/SpecialFunctions/NormalizedBessel.lean` and
the profile `Φ_μ = Γ(μ + 1) Λ_μ` of `ClassicalAnalysis/SpecialFunctions/BesselProfile.lean`.

## Main results

* `besselJ_eq_rpow_mul_tsum`, `besselJ_eq_rpow_mul_normalizedBessel` —
  `J_ν(z) = (z/2)^ν ∑ₖ (−1)ᵏ/(k! Γ(k + ν + 1)) (z/2)^{2k} = (z/2)^ν Λ_ν(z²)` for `z > 0`.
* `besselProfile_sq_eq_besselJ`, `besselProfile_eq_besselJ_sqrt` —
  `Φ_μ(z²) = Γ(μ + 1) 2^μ z^{−μ} J_μ(z)`; `besselProfile_neg_half_eq_besselJ`,
  `besselProfile_half_eq_besselJ`, `besselProfile_three_halves_eq_besselJ`,
  `besselProfile_five_halves_eq_besselJ` — the half-integer orders `−1/2, 1/2, 3/2, 5/2`.
* `hasDerivAt_besselJ`, `besselJ_sub_recurrence` — `J_ν′ = J_{ν−1} − (ν/z) J_ν` and
  `J_{ν−1} − (2ν/z) J_ν = −J_{ν+1}`; `hasDerivAt_besselJ_succ` — `J_ν′ = −J_{ν+1} + (ν/z) J_ν` for
  `ν > −1` [BDeSS09, p. 6]; `besselJ_eq_rpow_mul_tsum_I` — the series with `(iz/2)^{2ℓ}` [BDeSS09, (3)]; `besselJ_half`, `besselJ_neg_half` —
  `J_{1/2}(z) = (πz/2)^{−1/2} sin z`, `J_{−1/2}(z) = (πz/2)^{−1/2} cos z`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real

namespace ClassicalAnalysis

/-! ## The Bessel function of the first kind -/

/-- **The Bessel function of the first kind** [DDG23, Theorem 2.10, p. 7], by its series:
`J_ν(z) = ∑ₖ (−1)ᵏ/(k! Γ(k + ν + 1)) (z/2)^{2k+ν}`, meant for `z > 0`. -/
def besselJ (ν z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k / (k.factorial * Gamma (k + ν + 1)) * (z / 2) ^ (((2 * k : ℕ) : ℝ) + ν)

/-- `J_ν(z) = (z/2)^ν ∑ₖ (−1)ᵏ/(k! Γ(k + ν + 1)) (z/2)^{2k}` for `z > 0`. -/
theorem besselJ_eq_rpow_mul_tsum {ν z : ℝ} (hz : 0 < z) :
    besselJ ν z = (z / 2) ^ ν *
      ∑' k : ℕ, (-1) ^ k / (k.factorial * Gamma (k + ν + 1)) * (z / 2) ^ (2 * k) := by
  rw [besselJ, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [rpow_add (by positivity), rpow_natCast]
  ring

/-- **`J_ν(z) = (z/2)^ν Λ_ν(z²)`** for `z > 0`: the Bessel function in terms of the normalized
one. -/
theorem besselJ_eq_rpow_mul_normalizedBessel (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    besselJ ν z = (z / 2) ^ ν * normalizedBessel ν (z ^ 2) := by
  rw [besselJ_eq_rpow_mul_tsum hz, normalizedBessel]
  congr 1
  refine tsum_congr fun j => ?_
  have e : (-(1 / 4 : ℝ)) ^ j = (-1) ^ j * (2⁻¹) ^ (2 * j) := by
    rw [pow_mul, ← mul_pow]; norm_num
  rw [normalizedBesselCoeff, e, div_pow, ← pow_mul, inv_pow]
  field_simp

/-! ## The Bessel profile through `J_μ` -/

/-- `Φ_μ(z²) = Γ(μ + 1) 2^μ z^{−μ} J_μ(z)` for `z > 0`. -/
theorem besselProfile_sq_eq_besselJ (μ : ℝ) {z : ℝ} (hz : 0 < z) :
    besselProfile μ (z ^ 2) = Gamma (μ + 1) * 2 ^ μ * z ^ (-μ) * besselJ μ z := by
  rw [besselJ_eq_rpow_mul_normalizedBessel μ hz, besselProfile, Real.div_rpow hz.le (by norm_num),
    Real.rpow_neg hz.le]
  have h1 : z ^ μ ≠ 0 := (Real.rpow_pos_of_pos hz μ).ne'
  have h2 : (2 : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) μ).ne'
  field_simp

/-- `Φ_μ(q) = Γ(μ + 1) 2^μ |w|^{−μ} J_μ(|w|)`, `|w| = √q`, for `q > 0`. -/
theorem besselProfile_eq_besselJ_sqrt (μ : ℝ) {q : ℝ} (hq : 0 < q) :
    besselProfile μ q = Gamma (μ + 1) * 2 ^ μ * √q ^ (-μ) * besselJ μ √q := by
  have h := besselProfile_sq_eq_besselJ μ (Real.sqrt_pos.2 hq)
  rwa [Real.sq_sqrt hq.le] at h

/-! ## Bessel functions of half-integer order -/

/-- `Φ_{−1/2}(q) = √(π/2) |w|^{1/2} J_{−1/2}(|w|)`. -/
theorem besselProfile_neg_half_eq_besselJ {q : ℝ} (hq : 0 < q) :
    besselProfile (-1 / 2) q = √(π / 2) * √q ^ (1 / 2 : ℝ) * besselJ (-1 / 2) √q := by
  rw [besselProfile_eq_besselJ_sqrt _ hq, gamma_half_mul_two_rpow]; norm_num

/-- `Φ_{1/2}(q) = √(π/2) |w|^{−1/2} J_{1/2}(|w|)`. -/
theorem besselProfile_half_eq_besselJ {q : ℝ} (hq : 0 < q) :
    besselProfile (1 / 2) q = √(π / 2) * √q ^ (-1 / 2 : ℝ) * besselJ (1 / 2) √q := by
  rw [besselProfile_eq_besselJ_sqrt _ hq, gamma_three_halves_mul_two_rpow]; norm_num

/-- `Φ_{3/2}(q) = 3 √(π/2) |w|^{−3/2} J_{3/2}(|w|)`. -/
theorem besselProfile_three_halves_eq_besselJ {q : ℝ} (hq : 0 < q) :
    besselProfile (3 / 2) q = 3 * √(π / 2) * √q ^ (-3 / 2 : ℝ) * besselJ (3 / 2) √q := by
  rw [besselProfile_eq_besselJ_sqrt _ hq, gamma_five_halves_mul_two_rpow]; norm_num

/-- `Φ_{5/2}(q) = 15 √(π/2) |w|^{−5/2} J_{5/2}(|w|)`. -/
theorem besselProfile_five_halves_eq_besselJ {q : ℝ} (hq : 0 < q) :
    besselProfile (5 / 2) q = 15 * √(π / 2) * √q ^ (-5 / 2 : ℝ) * besselJ (5 / 2) √q := by
  rw [besselProfile_eq_besselJ_sqrt _ hq, gamma_seven_halves_mul_two_rpow]; norm_num

/-! ## Bessel identities -/

/-- **`J_ν′ = J_{ν−1} − (ν/z) J_ν`** for `ν > 0`, `z > 0`. -/
theorem hasDerivAt_besselJ {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) z - ν / z * besselJ ν z) z := by
  have h := hasDerivAt_rpow_mul_normalizedBessel hν hz
  rw [← besselJ_eq_rpow_mul_normalizedBessel (ν - 1) hz,
    ← besselJ_eq_rpow_mul_normalizedBessel ν hz] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact besselJ_eq_rpow_mul_normalizedBessel ν hy

/-- **`J_{ν−1} − (2ν/z) J_ν = −J_{ν+1}`** for `ν > 0`, `z > 0`. -/
theorem besselJ_sub_recurrence {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    besselJ (ν - 1) z - 2 * ν / z * besselJ ν z = -besselJ (ν + 1) z := by
  rw [besselJ_eq_rpow_mul_normalizedBessel (ν - 1) hz, besselJ_eq_rpow_mul_normalizedBessel ν hz,
    besselJ_eq_rpow_mul_normalizedBessel (ν + 1) hz]
  exact rpow_mul_normalizedBessel_recurrence hν hz

/-- **`J_{1/2}(z) = (πz/2)^{−1/2} sin z`** for `z > 0`. -/
theorem besselJ_half {z : ℝ} (hz : 0 < z) :
    besselJ (1 / 2) z = (π * z / 2) ^ (-1 / 2 : ℝ) * Real.sin z := by
  have h := besselProfile_half_eq_besselJ (pow_pos hz 2)
  rw [Real.sqrt_sq hz.le] at h
  have hs := mul_besselProfile_half_sq z
  have ha : z ^ (-1 / 2 : ℝ) * z ^ (-1 / 2 : ℝ) * z = 1 := by
    rw [← Real.rpow_add hz, ← Real.rpow_add_one hz.ne']; norm_num
  have hp : 0 < √(π / 2) := Real.sqrt_pos.2 (by positivity)
  rw [pi_mul_div_two_rpow_neg_half hz, ← hs, h, div_mul_eq_mul_div, eq_div_iff hp.ne']
  linear_combination -(√(π / 2) * besselJ (1 / 2) z) * ha

/-- **`J_{−1/2}(z) = (πz/2)^{−1/2} cos z`** for `z > 0`. -/
theorem besselJ_neg_half {z : ℝ} (hz : 0 < z) :
    besselJ (-1 / 2) z = (π * z / 2) ^ (-1 / 2 : ℝ) * Real.cos z := by
  have h := besselProfile_neg_half_eq_besselJ (pow_pos hz 2)
  rw [Real.sqrt_sq hz.le] at h
  have hc := besselProfile_neg_half_sq z
  have ha : z ^ (-1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hz]; norm_num
  have hp : 0 < √(π / 2) := Real.sqrt_pos.2 (by positivity)
  rw [pi_mul_div_two_rpow_neg_half hz, ← hc, h, div_mul_eq_mul_div, eq_div_iff hp.ne']
  linear_combination -(√(π / 2) * besselJ (-1 / 2) z) * ha

/-- **`J_ν′ = −J_{ν+1} + (ν/z) J_ν`** for `ν > −1`, `z > 0`. -/
theorem hasDerivAt_besselJ_succ {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) :
    HasDerivAt (besselJ ν) (-besselJ (ν + 1) z + ν / z * besselJ ν z) z := by
  have h1 := ((hasDerivAt_id z).div_const 2).rpow_const (p := ν) (Or.inl (by simp [hz.ne']))
  have h2 := (hasDerivAt_normalizedBessel hν (z ^ 2)).comp z (hasDerivAt_pow 2 z)
  have hw : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
  have hd : HasDerivAt (besselJ ν) _ z := (h1.mul h2).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [besselJ_eq_rpow_mul_normalizedBessel ν hy]; rfl)
  refine hd.congr_deriv ?_
  simp only [id, Function.comp_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  rw [besselJ_eq_rpow_mul_normalizedBessel _ hz, besselJ_eq_rpow_mul_normalizedBessel _ hz,
    Real.rpow_add_one (by positivity), hw]
  field_simp
  ring

/-- **(3)**: `J_ν(z) = (z/2)^ν ∑_ℓ (iz/2)^{2ℓ}/(ℓ! Γ(ν + ℓ + 1))` for `z > 0`. -/
theorem besselJ_eq_rpow_mul_tsum_I {ν z : ℝ} (hz : 0 < z) :
    (besselJ ν z : ℂ) = (((z / 2) ^ ν : ℝ) : ℂ) *
      ∑' l : ℕ, (Complex.I * z / 2) ^ (2 * l) / ((l.factorial : ℂ) * (Gamma (ν + l + 1) : ℂ)) := by
  rw [besselJ_eq_rpow_mul_tsum hz, Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun l => ?_
  rw [pow_mul (Complex.I * z / 2), show (Complex.I * z / 2) ^ 2 = -((z : ℂ) / 2) ^ 2 by
    rw [mul_div_assoc, mul_pow, Complex.I_sq]; ring, neg_pow]
  push_cast
  rw [show (l : ℝ) + ν + 1 = ν + l + 1 by ring]
  ring_nf
  rw [show ((-1 : ℂ) / 4) ^ l = (-1) ^ l * (1 / 2) ^ (l * 2) by
    rw [mul_comm l 2, pow_mul, ← mul_pow]; norm_num]
  ring

end ClassicalAnalysis
