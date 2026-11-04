/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Joukowski radius and the ellipses with foci `±1`

For `z ∈ ℂ` let `s(z) = (|z − 1| + |z + 1|)/2 ≥ 1`; the **Joukowski radius** is
`ρ(z) = s + √(s² − 1)` (`joukowskiRadius`). If `z = (ζ + ζ⁻¹)/2` with `|ζ| ≥ 1`, then `ρ(z) = |ζ|`
(`joukowskiRadius_eq_norm`), and such a `ζ` exists for every `z` (`exists_joukowski`): the ellipse
with foci `±1` through `z` has focal-distance sum `|ζ| + |ζ|⁻¹`.  `ρ` is continuous, at least
`max 1 |z|`, and `1` on `[−1, 1]`.

The closed ellipse `ellipse R = {ρ ≤ R}` is compact, and the Green function
`joukowskiGreen R = log ρ / log R` of `ℂ ∖ [−1, 1]` with pole at `∞` is continuous, `0` on
`[−1, 1]` and between `0` and `1` on `ellipse R`, `R > 1`.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace ClassicalAnalysis

/-- The Joukowski radius of `z`: the `ρ ≥ 1` with `z = (ζ + ζ⁻¹)/2` for some `|ζ| = ρ`, that is
`|z + √(z² − 1)|` on the branch of modulus `≥ 1`.  It is written without a branch: the ellipse with
foci `±1` through `z` has `|z − 1| + |z + 1| = ρ + ρ⁻¹`, so with `s` half that sum,
`ρ = s + √(s² − 1)`.  It is `1` exactly on `[−1, 1]`. -/
def joukowskiRadius (z : ℂ) : ℝ :=
  (‖z - 1‖ + ‖z + 1‖) / 2 + √(((‖z - 1‖ + ‖z + 1‖) / 2) ^ 2 - 1)

/-- The closed ellipse with foci `±1` and Joukowski radius `R`, semi-axes `(R ± R⁻¹)/2`. -/
def ellipse (R : ℝ) : Set ℂ :=
  {z | joukowskiRadius z ≤ R}

/-- The Green function of `ℂ ∖ [−1, 1]` with pole at `∞`, normalised to be `1` on
`∂ (ellipse R)`: `h(z) = log ρ(z) / log R`.  It is `0` on `[−1, 1]`. -/
def joukowskiGreen (R : ℝ) (z : ℂ) : ℝ :=
  Real.log (joukowskiRadius z) / Real.log R

theorem continuous_joukowskiRadius : Continuous joukowskiRadius := by
  unfold joukowskiRadius
  fun_prop

/-- Half the focal-distance sum is at least `1` and at least `‖z‖`. -/
theorem one_le_half_focal_sum (z : ℂ) : 1 ≤ (‖z - 1‖ + ‖z + 1‖) / 2 := by
  have := norm_sub_le (z + 1) (z - 1)
  have h2 : (z + 1) - (z - 1) = 2 := by ring
  rw [h2] at this
  simp at this
  linarith [norm_sub_rev z 1]

theorem norm_le_half_focal_sum (z : ℂ) : ‖z‖ ≤ (‖z - 1‖ + ‖z + 1‖) / 2 := by
  have := norm_add_le (z - 1) (z + 1)
  have h2 : (z - 1) + (z + 1) = 2 * z := by ring
  rw [h2, norm_mul] at this
  simp at this
  linarith

theorem half_focal_sum_le_joukowskiRadius (z : ℂ) :
    (‖z - 1‖ + ‖z + 1‖) / 2 ≤ joukowskiRadius z :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem one_le_joukowskiRadius (z : ℂ) : 1 ≤ joukowskiRadius z :=
  (one_le_half_focal_sum z).trans (half_focal_sum_le_joukowskiRadius z)

theorem joukowskiRadius_pos (z : ℂ) : 0 < joukowskiRadius z :=
  one_pos.trans_le (one_le_joukowskiRadius z)

theorem norm_le_joukowskiRadius (z : ℂ) : ‖z‖ ≤ joukowskiRadius z :=
  (norm_le_half_focal_sum z).trans (half_focal_sum_le_joukowskiRadius z)

theorem joukowskiRadius_ofReal {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    joukowskiRadius (t : ℂ) = 1 := by
  have h1 : ‖(t : ℂ) - 1‖ = 1 - t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [ht.2])]
    ring
  have h2 : ‖(t : ℂ) + 1‖ = t + 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht.1])]
  have h3 : (1 - t + (t + 1)) / 2 = 1 := by ring
  simp [joukowskiRadius, h1, h2, h3]

/-- The Joukowski parametrisation: every `z` is `(ζ + ζ⁻¹)/2` for some `‖ζ‖ ≥ 1`. -/
theorem exists_joukowski (z : ℂ) : ∃ ζ : ℂ, 1 ≤ ‖ζ‖ ∧ z = (ζ + ζ⁻¹) / 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (z ^ 2 - 1)
  have hprod : (z + w) * (z - w) = 1 := by linear_combination hw
  have hne : z + w ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hinv : (z + w)⁻¹ = z - w := inv_eq_of_mul_eq_one_right hprod
  have hnorm : ‖z + w‖ * ‖z - w‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  rcases le_total 1 ‖z + w‖ with h | h
  · exact ⟨z + w, h, by rw [hinv]; ring⟩
  · refine ⟨z - w, ?_, ?_⟩
    · nlinarith [norm_nonneg (z + w), norm_nonneg (z - w)]
    · have hne' : z - w ≠ 0 := right_ne_zero_of_mul_eq_one hprod
      have hinv' : (z - w)⁻¹ = z + w := inv_eq_of_mul_eq_one_left hprod
      rw [hinv']; ring

/-- `ρ((ζ + ζ⁻¹)/2) = ‖ζ‖` for `‖ζ‖ ≥ 1`. -/
theorem joukowskiRadius_eq_norm {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) :
    joukowskiRadius ((ζ + ζ⁻¹) / 2) = ‖ζ‖ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have hr : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have e1 : (ζ + ζ⁻¹) / 2 - 1 = (ζ - 1) ^ 2 / (2 * ζ) := by field_simp; ring
  have e2 : (ζ + ζ⁻¹) / 2 + 1 = (ζ + 1) ^ 2 / (2 * ζ) := by field_simp; ring
  have par : ‖ζ - 1‖ ^ 2 + ‖ζ + 1‖ ^ 2 = 2 * ‖ζ‖ ^ 2 + 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hs : (‖(ζ + ζ⁻¹) / 2 - 1‖ + ‖(ζ + ζ⁻¹) / 2 + 1‖) / 2 = (‖ζ‖ + ‖ζ‖⁻¹) / 2 := by
    rw [e1, e2, norm_div, norm_div, norm_pow, norm_pow, norm_mul]
    simp only [Complex.norm_ofNat]
    field_simp
    linear_combination par
  have hsq : ((‖ζ‖ + ‖ζ‖⁻¹) / 2) ^ 2 - 1 = ((‖ζ‖ - ‖ζ‖⁻¹) / 2) ^ 2 := by ring_nf; field_simp; ring
  have hnn : 0 ≤ (‖ζ‖ - ‖ζ‖⁻¹) / 2 := by
    have : ‖ζ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hζ
    linarith
  rw [joukowskiRadius, hs, hsq, Real.sqrt_sq hnn]
  ring

theorem isClosed_ellipse (R : ℝ) : IsClosed (ellipse R) :=
  isClosed_le continuous_joukowskiRadius continuous_const

theorem ellipse_subset_closedBall (R : ℝ) : ellipse R ⊆ closedBall 0 R := fun z hz ↦ by
  simpa using (norm_le_joukowskiRadius z).trans hz

theorem isCompact_ellipse (R : ℝ) : IsCompact (ellipse R) :=
  (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_ellipse R) (ellipse_subset_closedBall R)

theorem ofReal_mem_ellipse {R : ℝ} (hR : 1 ≤ R) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (t : ℂ) ∈ ellipse R := by
  simp [ellipse, joukowskiRadius_ofReal ht, hR]

theorem continuous_joukowskiGreen (R : ℝ) : Continuous (joukowskiGreen R) :=
  (continuous_joukowskiRadius.log fun z ↦ (joukowskiRadius_pos z).ne').div_const _

theorem joukowskiGreen_ofReal (R : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    joukowskiGreen R (t : ℂ) = 0 := by
  simp [joukowskiGreen, joukowskiRadius_ofReal ht]

theorem joukowskiGreen_nonneg {R : ℝ} (hR : 1 < R) (z : ℂ) : 0 ≤ joukowskiGreen R z :=
  div_nonneg (Real.log_nonneg (one_le_joukowskiRadius z)) (Real.log_nonneg hR.le)

theorem joukowskiGreen_le_one {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : z ∈ ellipse R) :
    joukowskiGreen R z ≤ 1 :=
  div_le_one_of_le₀ (Real.log_le_log (joukowskiRadius_pos z) hz) (Real.log_nonneg hR.le)

end ClassicalAnalysis
