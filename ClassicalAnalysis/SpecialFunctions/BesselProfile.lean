/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.NormalizedBesselBounds

/-!
# The Bessel profile `Φ_μ = Γ(μ + 1) Λ_μ`

Clifford-free.  The normalized Bessel function `Λ_μ` of `ClassicalAnalysis.SpecialFunctions.NormalizedBessel`,
rescaled to value `1` at the origin:

  `Φ_μ(u) = Γ(μ + 1) Λ_μ(u) = ∑_j (−1)^j Γ(μ + 1) u^j / (4^j j! Γ(j + μ + 1))`,

so that `Φ_μ(z²) = Γ(μ + 1) (z/2)^{−μ} J_μ(z)` for `z > 0` (`besselProfile`).

## Main results

* `besselProfile_zero` — `Φ_μ(0) = 1`; `hasDerivAt_besselProfile` —
  `Φ_μ′ = −Φ_{μ+1}/(4(μ + 1))`; `besselProfile_recurrence` —
  `Φ_{μ+1}(u) − u Φ_{μ+2}(u)/(4(μ + 1)(μ + 2)) = Φ_μ(u)`.
* `abs_besselProfile_le_one`, `sqrt_mul_abs_besselProfile_succ_le` — for `μ ≥ −1/2`, `u ≥ 0`:
  `|Φ_μ(u)| ≤ 1` and `√u |Φ_{μ+1}(u)| ≤ 2(μ + 1)`.
* `hasTemperateGrowth_besselProfile_comp` — `x ↦ Φ_μ(q(x))` has temperate growth for `q ≥ 0` of
  temperate growth.
* `besselProfileCoeff`, `hasSum_besselProfile`, `abs_besselProfile_sub_sum_le` — the coefficients
  and **the Taylor bound** `|Φ_μ(u) − ∑_{j<J} c_j u^j| ≤ C u^J` on `[0, ∞)`.
* `besselProfile_neg_half_sq`, `mul_besselProfile_half_sq` — `Φ_{−1/2}(z²) = cos z`,
  `z Φ_{1/2}(z²) = sin z`; `pi_mul_div_two_rpow_neg_half`, `sqrt_rpow_neg_three_halves`,
  `sqrt_rpow_neg_five_halves` — the powers `(πz/2)^{−1/2}`, `(√q)^{−3/2}`, `(√q)^{−5/2}` of the
  half-integer closed forms.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace ClassicalAnalysis

/-- **The Bessel profile** `Φ_μ(u) = Γ(μ + 1) Λ_μ(u)`, with `Φ_μ(0) = 1`. -/
def besselProfile (μ u : ℝ) : ℝ := Gamma (μ + 1) * normalizedBessel μ u

variable {μ : ℝ}

theorem besselProfile_zero (hμ : -1 < μ) : besselProfile μ 0 = 1 := by
  rw [besselProfile, normalizedBessel_zero hμ]
  exact mul_inv_cancel₀ (Gamma_pos_of_pos (by linarith)).ne'

/-- `Φ_μ′ = −Φ_{μ+1}/(4(μ + 1))`. -/
theorem hasDerivAt_besselProfile (hμ : -1 < μ) (u : ℝ) :
    HasDerivAt (besselProfile μ) (-(besselProfile (μ + 1) u) / (4 * (μ + 1))) u := by
  have h := (hasDerivAt_normalizedBessel hμ u).const_mul (Gamma (μ + 1))
  have he : besselProfile μ = fun u => Gamma (μ + 1) * normalizedBessel μ u := rfl
  rw [he]
  convert h using 1
  have hμ1 : μ + 1 ≠ 0 := by linarith
  rw [besselProfile, Gamma_add_one hμ1]
  field_simp

theorem contDiff_besselProfile (hμ : -1 < μ) : ContDiff ℝ ∞ (besselProfile μ) :=
  contDiff_const.mul ((contDiff_normalizedBessel hμ).of_le le_top)

/-- **The three-term recurrence** `Φ_{μ+1}(u) − u Φ_{μ+2}(u)/(4(μ + 1)(μ + 2)) = Φ_μ(u)`. -/
theorem besselProfile_recurrence (hμ : -1 < μ) (u : ℝ) :
    besselProfile (μ + 1) u - u * besselProfile (μ + 2) u / (4 * (μ + 1) * (μ + 2)) =
      besselProfile μ u := by
  have hrec := normalizedBessel_recurrence hμ u
  have h1 : Gamma (μ + 1 + 1) = (μ + 1) * Gamma (μ + 1) := Gamma_add_one (by linarith)
  have h2 : Gamma (μ + 2 + 1) = (μ + 2) * ((μ + 1) * Gamma (μ + 1)) := by
    rw [Gamma_add_one (by linarith), show μ + 2 = μ + 1 + 1 by ring, h1]
  have hμ1 : μ + 1 ≠ 0 := by linarith
  have hμ2 : μ + 2 ≠ 0 := by linarith
  simp only [besselProfile, h1, h2]
  rw [← hrec]
  field_simp

/-- `|Φ_μ(u)| ≤ 1` for `μ ≥ −1/2`, `u ≥ 0`. -/
theorem abs_besselProfile_le_one (hμ : -1 / 2 ≤ μ) {u : ℝ} (hu : 0 ≤ u) :
    |besselProfile μ u| ≤ 1 :=
  abs_gamma_mul_normalizedBessel_le_one hμ hu

/-- `√u |Φ_{μ+1}(u)| ≤ 2(μ + 1)` for `μ ≥ −1/2`, `u ≥ 0`. -/
theorem sqrt_mul_abs_besselProfile_succ_le (hμ : -1 / 2 ≤ μ) {u : ℝ} (hu : 0 ≤ u) :
    √u * |besselProfile (μ + 1) u| ≤ 2 * (μ + 1) := by
  have h := sqrt_mul_abs_gamma_mul_normalizedBessel_succ_le hμ hu
  have h1 : Gamma (μ + 1 + 1) = (μ + 1) * Gamma (μ + 1) := Gamma_add_one (by linarith)
  have hμ1 : 0 ≤ μ + 1 := by linarith
  rw [besselProfile, h1, mul_assoc, abs_mul, abs_of_nonneg hμ1]
  nlinarith [Real.sqrt_nonneg u, abs_nonneg (Gamma (μ + 1) * normalizedBessel (μ + 1) u)]

/-- `x ↦ Φ_μ(q(x))` has temperate growth for `μ ≥ −1/2` and `q ≥ 0` of temperate growth. -/
theorem hasTemperateGrowth_besselProfile_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hμ : -1 / 2 ≤ μ) {q : E → ℝ} (hq : q.HasTemperateGrowth)
    (hq0 : ∀ x, 0 ≤ q x) : (fun x => besselProfile μ (q x)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (Gamma (μ + 1))).mul
    (hasTemperateGrowth_normalizedBessel_comp hμ hq hq0)

/-! ## The coefficients and the Taylor bound -/

/-- The coefficient `(−1/4)^j Γ(μ + 1)/(j! Γ(j + μ + 1))` of `uʲ` in `Φ_μ`. -/
def besselProfileCoeff (μ : ℝ) (j : ℕ) : ℝ := Gamma (μ + 1) * normalizedBesselCoeff μ j

theorem hasSum_besselProfile (hμ : -1 < μ) (u : ℝ) :
    HasSum (fun j => besselProfileCoeff μ j * u ^ j) (besselProfile μ u) := by
  simpa [besselProfileCoeff, besselProfile, mul_assoc] using
    (hasSum_normalizedBessel hμ u).mul_left (Gamma (μ + 1))

theorem summable_abs_besselProfileCoeff (hμ : -1 < μ) :
    Summable (fun j => |besselProfileCoeff μ j|) := by
  have h := (summable_abs_normalizedBesselCoeff hμ 1).mul_left |Gamma (μ + 1)|
  refine h.congr fun j => ?_
  simp [besselProfileCoeff, abs_mul]

/-- **The Taylor bound**: for `μ ≥ −1/2` and every `J`, there is `C` with
`|Φ_μ(u) − ∑_{j<J} c_j u^j| ≤ C u^J` for all `u ≥ 0`. -/
theorem abs_besselProfile_sub_sum_le (hμ : -1 / 2 ≤ μ) (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u, 0 ≤ u →
      |besselProfile μ u - ∑ j ∈ Finset.range J, besselProfileCoeff μ j * u ^ j| ≤ C * u ^ J := by
  have hμ' : -1 < μ := by linarith
  set S := ∑' j, |besselProfileCoeff μ j| with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨S + 1 + S, by positivity, fun u hu => ?_⟩
  rcases le_or_gt u 1 with h1 | h1
  · -- the tail of the series
    have htail := (hasSum_nat_add_iff' J).2 (hasSum_besselProfile hμ' u)
    rw [← htail.tsum_eq]
    have hb : ∀ j, |besselProfileCoeff μ (j + J) * u ^ (j + J)| ≤
        |besselProfileCoeff μ (j + J)| * u ^ J := fun j => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu _), pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg hu _)
        (pow_le_one₀ hu h1)) (abs_nonneg _)
    have hsum : Summable (fun j => |besselProfileCoeff μ (j + J)| * u ^ J) :=
      ((summable_nat_add_iff J).2 (summable_abs_besselProfileCoeff hμ')).mul_right _
    calc |∑' j, besselProfileCoeff μ (j + J) * u ^ (j + J)|
        ≤ ∑' j, |besselProfileCoeff μ (j + J)| * u ^ J := by
          have hs1 : Summable (fun j => |besselProfileCoeff μ (j + J) * u ^ (j + J)|) :=
            hsum.of_nonneg_of_le (fun _ => abs_nonneg _) hb
          refine le_trans ?_ (hs1.tsum_le_tsum hb hsum)
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun j =>
            besselProfileCoeff μ (j + J) * u ^ (j + J)) (by simpa [Real.norm_eq_abs] using hs1)
      _ = (∑' j, |besselProfileCoeff μ (j + J)|) * u ^ J := tsum_mul_right
      _ ≤ (S + 1 + S) * u ^ J := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu _)
          have := (summable_abs_besselProfileCoeff hμ').sum_add_tsum_nat_add J
          have hfin : 0 ≤ ∑ j ∈ Finset.range J, |besselProfileCoeff μ j| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
  · have huJ : 1 ≤ u ^ J := one_le_pow₀ h1.le
    have hfin : |∑ j ∈ Finset.range J, besselProfileCoeff μ j * u ^ j| ≤ S * u ^ J := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ Finset.range J, |besselProfileCoeff μ j * u ^ j|
          ≤ ∑ j ∈ Finset.range J, |besselProfileCoeff μ j| * u ^ J := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hu _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le
              (Finset.mem_range.1 hj).le) (abs_nonneg _)
        _ = (∑ j ∈ Finset.range J, |besselProfileCoeff μ j|) * u ^ J := by
            rw [Finset.sum_mul]
        _ ≤ S * u ^ J := mul_le_mul_of_nonneg_right
            ((summable_abs_besselProfileCoeff hμ').sum_le_tsum _ fun _ _ => abs_nonneg _)
            (pow_nonneg hu _)
    calc |besselProfile μ u - ∑ j ∈ Finset.range J, besselProfileCoeff μ j * u ^ j|
        ≤ |besselProfile μ u| + |∑ j ∈ Finset.range J, besselProfileCoeff μ j * u ^ j| :=
          abs_sub _ _
      _ ≤ 1 * u ^ J + S * u ^ J := add_le_add
          ((abs_besselProfile_le_one hμ hu).trans (by simpa using huJ)) hfin
      _ ≤ (S + 1 + S) * u ^ J := by nlinarith

/-! ## Half-integer orders -/

/-- `Φ_{−1/2}(z²) = cos z`. -/
theorem besselProfile_neg_half_sq (z : ℝ) : besselProfile (-1 / 2) (z ^ 2) = Real.cos z := by
  rw [besselProfile, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  exact gamma_mul_normalizedBessel_neg_half_sq z

/-- `z Φ_{1/2}(z²) = sin z`. -/
theorem mul_besselProfile_half_sq (z : ℝ) : z * besselProfile (1 / 2) (z ^ 2) = Real.sin z := by
  rw [besselProfile, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  exact mul_gamma_mul_normalizedBessel_half_sq z

/-- `(πz/2)^{−1/2} = z^{−1/2}/√(π/2)`. -/
theorem pi_mul_div_two_rpow_neg_half {z : ℝ} (hz : 0 < z) :
    (π * z / 2) ^ (-1 / 2 : ℝ) = z ^ (-1 / 2 : ℝ) / √(π / 2) := by
  rw [show π * z / 2 = π / 2 * z by ring, Real.mul_rpow (by positivity) hz.le,
    show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  ring

/-- `(√q)^{−3/2} = (√q)^{−1/2}/√q` for `q > 0`. -/
theorem sqrt_rpow_neg_three_halves {q : ℝ} (hq : 0 < q) :
    √q ^ (-3 / 2 : ℝ) = √q ^ (-1 / 2 : ℝ) / √q := by
  rw [← Real.rpow_sub_one (Real.sqrt_pos.2 hq).ne']; norm_num

/-- `(√q)^{−5/2} = (√q)^{−3/2}/√q` for `q > 0`. -/
theorem sqrt_rpow_neg_five_halves {q : ℝ} (hq : 0 < q) :
    √q ^ (-5 / 2 : ℝ) = √q ^ (-3 / 2 : ℝ) / √q := by
  rw [← Real.rpow_sub_one (Real.sqrt_pos.2 hq).ne']; norm_num

end ClassicalAnalysis
