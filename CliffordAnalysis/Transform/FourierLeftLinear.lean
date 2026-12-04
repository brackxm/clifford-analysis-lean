/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierRight

/-!
# Left `A`-linearity of the right hypercomplex Fourier transforms

[BDS82, 30.5, p. 247]. The right transforms `φFⱼ`, `φFⱼ⁻¹`, `φF` and `φF⁻¹` carry their kernels on
the right of the function, so they commute with left multiplication by a Clifford number `c`:
`(c w)Fⱼ = c (wFⱼ)`, and likewise for `Fⱼ⁻¹`, `F` and `F⁻¹`. The mirror of
`Transform/FourierRightLinear.lean`.

* `integral_cliffordCoordMul_mul_left` — `∫ (c w) K = c ∫ w K` when `w K` is integrable: the left
  multiplication `𝕄 c` is a continuous linear map, commuted with the integral.
* `integrable_cliffordCoordMul_bounded_right` — an integrable function times a bounded measurable
  factor on the right is integrable.
* `slotFourierRight_mul_left`, `slotInverseRight_mul_left` — **the right one-variable transforms in
  the slot `j` are left `A`-linear**, for `w` integrable on every line in the direction `eⱼ`.
* `boundaryFourierRight_mul_left`, `boundaryFourierRightInv_mul_left` — **the right transforms
  `F` and `F⁻¹` are left `A`-linear**, for `w` integrable.

## Conventions and deviations

Values in the coordinates `EuclideanCliffordCoordinates n`, the product `𝕄 = cliffordMulCoord n`.
As for the right linearity of the left transforms, `w` is integrable (on the lines, for the
one-variable transforms): the Bochner integral of a non-integrable function is `0`, and with `c` a
zero divisor `c w` can be integrable when `w` is not.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n

/-- **Left multiplication commutes with the integral of a right kernel**: for `w K` integrable,
`∫ (c w) K = c ∫ w K`. -/
theorem integral_cliffordCoordMul_mul_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K w : α → EuclideanCliffordCoordinates n} (h : Integrable (fun s => 𝕄 (w s) (K s)) μ)
    (c : EuclideanCliffordCoordinates n) :
    ∫ s, 𝕄 (𝕄 c (w s)) (K s) ∂μ = 𝕄 c (∫ s, 𝕄 (w s) (K s) ∂μ) := by
  have h' : ∀ s, 𝕄 (𝕄 c (w s)) (K s) = 𝕄 c (𝕄 (w s) (K s)) := fun s =>
    cliffordMulCoord_assoc _ _ _
  simp only [h']
  exact ContinuousLinearMap.integral_comp_comm _ h

/-- An integrable function times a bounded measurable factor on the right is integrable. -/
theorem integrable_cliffordCoordMul_bounded_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K w : α → EuclideanCliffordCoordinates n} (hK : AEStronglyMeasurable K μ) {C : ℝ}
    (hC : ∀ s, ‖K s‖ ≤ C) (hw : Integrable w μ) : Integrable (fun s => 𝕄 (w s) (K s)) μ := by
  refine Integrable.mono' (hw.norm.mul_const (‖𝕄‖ * C))
    ((𝕄).aestronglyMeasurable_comp₂ hw.1 hK) (Filter.Eventually.of_forall fun s => ?_)
  refine ((𝕄).le_opNorm₂ _ _).trans ?_
  have hM := norm_nonneg (𝕄)
  have := mul_le_mul_of_nonneg_left (hC s) (mul_nonneg hM (norm_nonneg (w s)))
  nlinarith [norm_nonneg (w s)]

/-- **`φFⱼ` is left `A`-linear** ([BDS82, 30.5, p. 247]): `(c w)Fⱼ(x) = c (wFⱼ)(x)` for `w`
integrable on the line through `x` in the direction `eⱼ`. -/
theorem slotFourierRight_mul_left_apply (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (x : EuclideanPoint n)
    (hw : Integrable fun r : ℝ => w (Function.update x j r)) (c : EuclideanCliffordCoordinates n) :
    slotFourierRight j (fun t => 𝕄 c (w t)) x = 𝕄 c (slotFourierRight j w x) :=
  integral_cliffordCoordMul_mul_left (K := fun r : ℝ => 𝔈 (expFactor (r * x j) j))
    (w := fun r : ℝ => w (Function.update x j r)) (integrable_cliffordCoordMul_bounded_right
      ((continuous_expFactor j).comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      (fun _ => norm_expFactor_le _ j) hw) c

/-- **`φFⱼ` is left `A`-linear** ([BDS82, 30.5, p. 247]): `(c w)Fⱼ = c (wFⱼ)` for `w` integrable
on every line in the direction `eⱼ`. -/
theorem slotFourierRight_mul_left (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ∀ x : EuclideanPoint n, Integrable fun r : ℝ => w (Function.update x j r))
    (c : EuclideanCliffordCoordinates n) :
    slotFourierRight j (fun t => 𝕄 c (w t)) = fun x => 𝕄 c (slotFourierRight j w x) :=
  funext fun x => slotFourierRight_mul_left_apply j x (hw x) c

/-- **`φFⱼ⁻¹` is left `A`-linear** ([BDS82, 30.5, p. 247]): `(c w)Fⱼ⁻¹(t) = c (wFⱼ⁻¹)(t)` for `w`
integrable on the line through `t` in the direction `eⱼ`. -/
theorem slotInverseRight_mul_left_apply (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (t : EuclideanPoint n)
    (hw : Integrable fun y : ℝ => w (Function.update t j y)) (c : EuclideanCliffordCoordinates n) :
    slotInverseRight j (fun s => 𝕄 c (w s)) t = 𝕄 c (slotInverseRight j w t) := by
  have h := integral_cliffordCoordMul_mul_left
    (K := fun y : ℝ => 𝔈 (expFactor (-(y * t j)) j))
    (w := fun y : ℝ => w (Function.update t j y)) (integrable_cliffordCoordMul_bounded_right
      ((continuous_expFactor j).comp (continuous_id.mul continuous_const).neg).aestronglyMeasurable
      (fun _ => norm_expFactor_le _ j) hw) c
  unfold slotInverseRight
  beta_reduce
  rw [h, map_smul]

/-- **`φFⱼ⁻¹` is left `A`-linear** ([BDS82, 30.5, p. 247]): `(c w)Fⱼ⁻¹ = c (wFⱼ⁻¹)` for `w`
integrable on every line in the direction `eⱼ`. -/
theorem slotInverseRight_mul_left (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ∀ t : EuclideanPoint n, Integrable fun y : ℝ => w (Function.update t j y))
    (c : EuclideanCliffordCoordinates n) :
    slotInverseRight j (fun s => 𝕄 c (w s)) = fun t => 𝕄 c (slotInverseRight j w t) :=
  funext fun t => slotInverseRight_mul_left_apply j t (hw t) c

/-- **`φF` is left `A`-linear** ([BDS82, 30.5, p. 247]): `(c w)F = c (wF)` for `w` integrable. -/
theorem boundaryFourierRight_mul_left {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Integrable w) (c : EuclideanCliffordCoordinates n) :
    boundaryFourierRight (fun t => 𝕄 c (w t)) = fun x => 𝕄 c (boundaryFourierRight w x) := by
  funext x
  have h := integral_cliffordCoordMul_mul_left (K := fun t => 𝔈 (cliffordExpBoundary t x))
    (w := w) (integrable_cliffordCoordMul_bounded_right
      (continuous_cliffordExpBoundary_left x).aestronglyMeasurable
      (fun t => norm_cliffordExpBoundary_le t x) hw) c
  unfold boundaryFourierRight
  exact h

/-- **`φF⁻¹` is left `A`-linear** ([BDS82, 30.5, p. 247]): `(c w)F⁻¹ = c (wF⁻¹)` for `w`
integrable. -/
theorem boundaryFourierRightInv_mul_left {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Integrable w) (c : EuclideanCliffordCoordinates n) :
    boundaryFourierRightInv (fun x => 𝕄 c (w x)) = fun t => 𝕄 c (boundaryFourierRightInv w t) := by
  funext t
  have hK : Continuous fun x : EuclideanPoint n =>
      𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x) := by
    have h2 : Continuous fun x : EuclideanPoint n =>
        ((t, x) : EuclideanPoint n × EuclideanPoint n) := continuous_const.prodMk continuous_id
    have h3 := continuous_cliffordExpProduct_neg_reverse.comp h2
    exact h3
  have h := integral_cliffordCoordMul_mul_left
    (K := fun x => 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (w := w)
    (integrable_cliffordCoordMul_bounded_right hK.aestronglyMeasurable
      (fun x => norm_cliffordExpProduct_neg_reverse_le t x) hw) c
  unfold boundaryFourierRightInv
  beta_reduce
  rw [h, map_smul]

end CliffordAnalysis
