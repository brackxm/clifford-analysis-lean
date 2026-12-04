/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierRightLinear
public import CliffordAnalysis.Transform.FourierLeftLinear

/-!
# `A`-linearity of the hypercomplex Fourier transforms on test functions

[BDS82, 30.3, p. 246; 30.4–30.5, p. 247]. In the source's setting of test functions the
integrability hypotheses of `Transform/FourierRightLinear.lean` and
`Transform/FourierLeftLinear.lean` disappear: a smooth function with compact support is
integrable, so for every Clifford number `c` the left transforms are right `A`-linear and the right
transforms are left `A`-linear.

* `integrable_update_of_hasCompactSupport` — a continuous function with compact support is
  integrable on every line in the slot `j`.
* `slotFourier_mul_right_of_hasCompactSupport`, `slotInverse_mul_right_of_hasCompactSupport`,
  `slotFourierRight_mul_left_of_hasCompactSupport`,
  `slotInverseRight_mul_left_of_hasCompactSupport` — the same for the one-variable transforms:
  `Fⱼ(w c) = (Fⱼ w) c`, `Fⱼ⁻¹(w c) = (Fⱼ⁻¹ w) c`, `(c w)Fⱼ = c (wFⱼ)`, `(c w)Fⱼ⁻¹ = c (wFⱼ⁻¹)`.
* `boundaryFourier_mul_right_of_hasCompactSupport`,
  `boundaryFourierInv_mul_right_of_hasCompactSupport` — `F(w c) = (F w) c`,
  `F⁻¹(w c) = (F⁻¹ w) c`.
* `boundaryFourierRight_mul_left_of_hasCompactSupport`,
  `boundaryFourierRightInv_mul_left_of_hasCompactSupport` — `(c w)F = c (wF)`,
  `(c w)F⁻¹ = c (wF⁻¹)` for the right transforms.

## Conventions and deviations

Test functions are, as in the other §30 modules, `w` with `ContDiff ℝ ∞ w` and
`HasCompactSupport w`; only continuity is used. Values in the coordinates
`EuclideanCliffordCoordinates n`, the product `𝕄 = cliffordMulCoord n`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord n

/-- A continuous function with compact support is integrable on every line in the slot `j`. -/
theorem integrable_update_of_hasCompactSupport
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hs : HasCompactSupport w) (j : Fin n) (x : EuclideanPoint n) :
    Integrable fun r : ℝ => w (Function.update x j r) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : EuclideanPoint n)
  refine integrable_update_of_bound j hw (R := R) (fun y hy => ?_) x
  have hj := norm_le_pi_norm y j
  rw [Real.norm_eq_abs] at hj
  exact eq_zero_of_tsupport_subset_closedBall hR (hy.trans_le hj)

/-- **`Fⱼ` is right `A`-linear on test functions** ([BDS82, 30.3, p. 246]):
`Fⱼ(w c) = (Fⱼ w) c`. -/
theorem slotFourier_mul_right_of_hasCompactSupport (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (c : EuclideanCliffordCoordinates n) :
    slotFourier j (fun t => 𝕄 (w t) c) = fun x => 𝕄 (slotFourier j w x) c :=
  slotFourier_mul_right j (integrable_update_of_hasCompactSupport hw.continuous hs j) c

/-- **`Fⱼ⁻¹` is right `A`-linear on test functions** ([BDS82, 30.3, p. 246]):
`Fⱼ⁻¹(w c) = (Fⱼ⁻¹ w) c`. -/
theorem slotInverse_mul_right_of_hasCompactSupport (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (c : EuclideanCliffordCoordinates n) :
    slotInverse j (fun s => 𝕄 (w s) c) = fun t => 𝕄 (slotInverse j w t) c :=
  slotInverse_mul_right j (integrable_update_of_hasCompactSupport hw.continuous hs j) c

/-- **`φFⱼ` is left `A`-linear on test functions** ([BDS82, 30.5, p. 247]):
`(c w)Fⱼ = c (wFⱼ)`. -/
theorem slotFourierRight_mul_left_of_hasCompactSupport (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (c : EuclideanCliffordCoordinates n) :
    slotFourierRight j (fun t => 𝕄 c (w t)) = fun x => 𝕄 c (slotFourierRight j w x) :=
  slotFourierRight_mul_left j (integrable_update_of_hasCompactSupport hw.continuous hs j) c

/-- **`φFⱼ⁻¹` is left `A`-linear on test functions** ([BDS82, 30.5, p. 247]):
`(c w)Fⱼ⁻¹ = c (wFⱼ⁻¹)`. -/
theorem slotInverseRight_mul_left_of_hasCompactSupport (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (c : EuclideanCliffordCoordinates n) :
    slotInverseRight j (fun s => 𝕄 c (w s)) = fun t => 𝕄 c (slotInverseRight j w t) :=
  slotInverseRight_mul_left j (integrable_update_of_hasCompactSupport hw.continuous hs j) c

/-- **`F` is right `A`-linear on test functions** ([BDS82, 30.3, p. 246]): `F(w c) = (F w) c`. -/
theorem boundaryFourier_mul_right_of_hasCompactSupport
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (c : EuclideanCliffordCoordinates n) :
    boundaryFourier (fun t => 𝕄 (w t) c) = fun x => 𝕄 (boundaryFourier w x) c :=
  boundaryFourier_mul_right (hw.continuous.integrable_of_hasCompactSupport hs) c

/-- **`F⁻¹` is right `A`-linear on test functions** ([BDS82, 30.4, p. 247]):
`F⁻¹(w c) = (F⁻¹ w) c`. -/
theorem boundaryFourierInv_mul_right_of_hasCompactSupport
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (c : EuclideanCliffordCoordinates n) :
    boundaryFourierInv (fun x => 𝕄 (w x) c) = fun t => 𝕄 (boundaryFourierInv w t) c :=
  boundaryFourierInv_mul_right (hw.continuous.integrable_of_hasCompactSupport hs) c

/-- **`φF` is left `A`-linear on test functions** ([BDS82, 30.5, p. 247]): `(c w)F = c (wF)`. -/
theorem boundaryFourierRight_mul_left_of_hasCompactSupport
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (c : EuclideanCliffordCoordinates n) :
    boundaryFourierRight (fun t => 𝕄 c (w t)) = fun x => 𝕄 c (boundaryFourierRight w x) :=
  boundaryFourierRight_mul_left (hw.continuous.integrable_of_hasCompactSupport hs) c

/-- **`φF⁻¹` is left `A`-linear on test functions** ([BDS82, 30.5, p. 247]):
`(c w)F⁻¹ = c (wF⁻¹)`. -/
theorem boundaryFourierRightInv_mul_left_of_hasCompactSupport
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (c : EuclideanCliffordCoordinates n) :
    boundaryFourierRightInv (fun x => 𝕄 c (w x)) = fun t => 𝕄 c (boundaryFourierRightInv w t) :=
  boundaryFourierRightInv_mul_left (hw.continuous.integrable_of_hasCompactSupport hs) c

end CliffordAnalysis
