/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierSchwartz

/-!
# Right `A`-linearity of the hypercomplex Fourier transforms

[BDS82, 30.3, p. 246]. The transforms `Fⱼ`, `Fⱼ⁻¹`, `F` and `F⁻¹` carry their kernels on the left
of the function, so they commute with right multiplication by a Clifford number `c`:
`Fⱼ(w c) = (Fⱼ w) c`, and likewise for `Fⱼ⁻¹`, `F` and `F⁻¹`.

* `integral_cliffordCoordMul_mul_right` — `∫ K (w c) = (∫ K w) c` when `K w` is integrable: the
  right multiplication `𝕄 · c` is a continuous linear map, commuted with the integral.
* `slotFourier_mul_right`, `slotInverse_mul_right` — **the one-variable transforms in the slot `j`
  are right `A`-linear**: `Fⱼ(w c) = (Fⱼ w) c`, `Fⱼ⁻¹(w c) = (Fⱼ⁻¹ w) c`, for `w` integrable on
  every line in the direction `eⱼ`.
* `boundaryFourier_mul_right`, `boundaryFourierInv_mul_right` — **`F` and `F⁻¹` are right
  `A`-linear**: `F(w c) = (F w) c`, `F⁻¹(w c) = (F⁻¹ w) c`, for `w` integrable.

## Conventions and deviations

Values in the coordinates `EuclideanCliffordCoordinates n`, the product `𝕄 = cliffordMulCoord n`.
The source states the linearity without hypotheses; here `w` is integrable (on the lines, for the
one-variable transforms). Some hypothesis is needed: the Bochner integral of a non-integrable
function is `0`, and with `c` a zero divisor `w c` can be integrable when `w` is not.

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

/-- **Right multiplication commutes with the integral of a left kernel**: for `K w` integrable,
`∫ K (w c) = (∫ K w) c`. -/
theorem integral_cliffordCoordMul_mul_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K w : α → EuclideanCliffordCoordinates n} (h : Integrable (fun s => 𝕄 (K s) (w s)) μ)
    (c : EuclideanCliffordCoordinates n) :
    ∫ s, 𝕄 (K s) (𝕄 (w s) c) ∂μ = 𝕄 (∫ s, 𝕄 (K s) (w s) ∂μ) c := by
  have h' : ∀ s, 𝕄 (K s) (𝕄 (w s) c) = (𝕄).flip c (𝕄 (K s) (w s)) := fun s => by
    rw [ContinuousLinearMap.flip_apply, ← cliffordMulCoord_assoc]
  simp only [h']
  rw [ContinuousLinearMap.integral_comp_comm _ h, ContinuousLinearMap.flip_apply]

/-- **`Fⱼ` is right `A`-linear** ([BDS82, 30.3, p. 246]): `Fⱼ(w c)(x) = Fⱼ w(x) c` for `w`
integrable on the line through `x` in the direction `eⱼ`. -/
theorem slotFourier_mul_right_apply (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (x : EuclideanPoint n)
    (hw : Integrable fun r : ℝ => w (Function.update x j r)) (c : EuclideanCliffordCoordinates n) :
    slotFourier j (fun t => 𝕄 (w t) c) x = 𝕄 (slotFourier j w x) c :=
  integral_cliffordCoordMul_mul_right (K := fun r : ℝ => 𝔈 (expFactor (r * x j) j))
    (w := fun r : ℝ => w (Function.update x j r)) (integrable_cliffordCoordMul_real
      ((continuous_expFactor j).comp (continuous_id.mul continuous_const))
      (fun _ => norm_expFactor_le _ j) hw) c

/-- **`Fⱼ` is right `A`-linear** ([BDS82, 30.3, p. 246]): `Fⱼ(w c) = (Fⱼ w) c` for `w`
integrable on every line in the direction `eⱼ`. -/
theorem slotFourier_mul_right (j : Fin n) {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ∀ x : EuclideanPoint n, Integrable fun r : ℝ => w (Function.update x j r))
    (c : EuclideanCliffordCoordinates n) :
    slotFourier j (fun t => 𝕄 (w t) c) = fun x => 𝕄 (slotFourier j w x) c :=
  funext fun x => slotFourier_mul_right_apply j x (hw x) c

/-- **`Fⱼ⁻¹` is right `A`-linear** ([BDS82, 30.3, p. 246]): `Fⱼ⁻¹(w c)(t) = Fⱼ⁻¹ w(t) c` for `w`
integrable on the line through `t` in the direction `eⱼ`. -/
theorem slotInverse_mul_right_apply (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (t : EuclideanPoint n)
    (hw : Integrable fun y : ℝ => w (Function.update t j y)) (c : EuclideanCliffordCoordinates n) :
    slotInverse j (fun s => 𝕄 (w s) c) t = 𝕄 (slotInverse j w t) c := by
  have h := integral_cliffordCoordMul_mul_right
    (K := fun y : ℝ => 𝔈 (expFactor (-(y * t j)) j))
    (w := fun y : ℝ => w (Function.update t j y)) (integrable_cliffordCoordMul_real
      ((continuous_expFactor j).comp (continuous_id.mul continuous_const).neg)
      (fun y => norm_expFactor_le _ j) hw) c
  unfold slotInverse
  beta_reduce
  rw [h, map_smul, smul_apply]

/-- **`Fⱼ⁻¹` is right `A`-linear** ([BDS82, 30.3, p. 246]): `Fⱼ⁻¹(w c) = (Fⱼ⁻¹ w) c` for `w`
integrable on every line in the direction `eⱼ`. -/
theorem slotInverse_mul_right (j : Fin n) {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ∀ t : EuclideanPoint n, Integrable fun y : ℝ => w (Function.update t j y))
    (c : EuclideanCliffordCoordinates n) :
    slotInverse j (fun s => 𝕄 (w s) c) = fun t => 𝕄 (slotInverse j w t) c :=
  funext fun t => slotInverse_mul_right_apply j t (hw t) c

/-- **`F` is right `A`-linear** ([BDS82, 30.3, p. 246]): `F(w c) = (F w) c` for `w` integrable. -/
theorem boundaryFourier_mul_right {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Integrable w) (c : EuclideanCliffordCoordinates n) :
    boundaryFourier (fun t => 𝕄 (w t) c) = fun x => 𝕄 (boundaryFourier w x) c := by
  funext x
  have h := integral_cliffordCoordMul_mul_right (K := fun t => 𝔈 (cliffordExpBoundary t x))
    (w := w) (integrable_boundaryFourier_integrand hw x) c
  unfold boundaryFourier
  exact h

/-- **`F⁻¹` is right `A`-linear** ([BDS82, 30.4, p. 247]): `F⁻¹(w c) = (F⁻¹ w) c` for `w`
integrable. -/
theorem boundaryFourierInv_mul_right {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Integrable w) (c : EuclideanCliffordCoordinates n) :
    boundaryFourierInv (fun x => 𝕄 (w x) c) = fun t => 𝕄 (boundaryFourierInv w t) c := by
  funext t
  have hK : Continuous fun x : EuclideanPoint n =>
      𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x) := by
    have h2 : Continuous fun x : EuclideanPoint n =>
        ((t, x) : EuclideanPoint n × EuclideanPoint n) := continuous_const.prodMk continuous_id
    have h3 := continuous_cliffordExpProduct_neg_reverse.comp h2
    exact h3
  have h := integral_cliffordCoordMul_mul_right
    (K := fun x => 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (w := w)
    (integrable_cliffordCoordMul hK (fun x => norm_cliffordExpProduct_neg_reverse_le t x) hw) c
  unfold boundaryFourierInv
  beta_reduce
  rw [h, map_smul, smul_apply]

end CliffordAnalysis
