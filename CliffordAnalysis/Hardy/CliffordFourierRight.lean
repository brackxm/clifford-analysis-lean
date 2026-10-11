/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CliffordFourierSchwartzContinuity
import CliffordAnalysis.Hardy.CliffordFourierIterated
import CliffordAnalysis.Harmonic.LaurentKernel

/-!
# The right hypercomplex Fourier transform

[BDS82, 30.5, p. 247]. With the kernel on the right, the one-variable transforms in the slot `j`

`φFⱼ(t₁, …, tⱼ₋₁, xⱼ, tⱼ₊₁, …, tₙ) = ∫ φ(t) exp(tⱼxⱼeⱼ) dtⱼ`   (`slotFourierRight`)

and the right hypercomplex Fourier transform

`φF(x) = ∫ φ(t) exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) dt`   (`boundaryFourierRight`).

* `φF = φF_m ∘ ⋯ ∘ F₁`, `F₁` applied first, for `φ` continuous with compact support
  (`boundaryFourierRight_eq_iterFourierRight`, `iterFourierRight`), the source's definition;
* each `Fⱼ` is inverted in its slot,
  `φFⱼ⁻¹(t) = (2π)⁻¹ ∫ φ(t₁, …, y, …, tₙ) exp(−tⱼ y eⱼ) dy` (`slotInverseRight`,
  `slotInverseRight_slotFourierRight`);
* `F` is a bijection of `S_(1)(ℝⁿ; A)` (`IsRapidlyDecreasing`, the same functions as
  `S_(r)(ℝⁿ; A)`) with inverse `φF⁻¹(t) = (2π)⁻ⁿ ∫ φ(x) exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) dx`
  (`boundaryFourierRightInv`, `IsRapidlyDecreasing.boundaryFourierRight`,
  `bijOn_boundaryFourierRight_isRapidlyDecreasing`, `rapidlyDecreasingFourierRightEquiv`), the
  inversion also on `L¹` (`boundaryFourierRightInv_boundaryFourierRight_of_integrable`,
  `boundaryFourierRight_boundaryFourierRightInv_of_integrable`), and `F`, `F⁻¹` are continuous for
  the seminorms `p_k` of [BDS82, 5.2, p. 32]
  (`exists_rapidlyDecreasingSeminorm_boundaryFourierRight_le`,
  `tendsto_rapidlyDecreasingSeminorm_boundaryFourierRight_sub` and the same for the inverse):
  "`F` is a topological automorphism of `S_(1)(ℝᵐ; A)`".

[BDS82, 30.6, p. 247] defines the transform of a tempered left `A`-distribution `T` by
`⟨FT, φ⟩ = ⟨T, φF⟩` and of a right one `S` by `⟨SF, φ⟩ = ⟨S, Fφ⟩`. The tempered distributions
are not formalized; what is proved is the multiplication formula that makes these definitions
extend the transform of functions, for `g` and `φ` continuous and integrable:

`∫ φF(x) g(x) dx = ∫ φ(t) Fg(t) dt`   (`integral_boundaryFourierRight_mul`),
`∫ g(x) Fφ(x) dx = ∫ gF(t) φ(t) dt`   (`integral_mul_boundaryFourier`),

so that, pairing a function `g` with test functions as `⟨T_g, φ⟩ = ∫ φ g` (left) and
`⟨S_g, φ⟩ = ∫ g φ` (right), a convention chosen here, `F T_g = T_{Fg}` and `S_g F = S_{gF}`.
The source's last sentence of 30.6 (`F` an automorphism of
`S*_(1)s(ℝᵐ; A)` and `S*_(1)b(ℝᵐ; A)`) is not covered.

## The argument

Not the source's "of course" (by analogy with 30.3–30.4), but a symmetry exchanging the two sides.
Reversion `a ↦ ã` is an anti-automorphism fixing every `exp(a eⱼ)`, and `ρ : eⱼ ↦ eₙ₊₁₋ⱼ`
(`indexRevAlgEquiv`) is an automorphism commuting with it (`indexRevAlgEquiv_reverse`). With
`R w(x) = (ρ w(xₙ, …, x₁))~` (`rightLeftFun`, an involution), `R` turns the left transform with the
kernel `∏_{j ∈ L} exp(sⱼtⱼeⱼ)` into the right transform with the kernel ordered by
`(L.map rev).reverse` (`rightLeftFun_kernelTransform`), which is `L` again for the kernels of `F`
and `F⁻¹`. Hence `φF = R F R φ` and `φF⁻¹ = R F⁻¹ R φ` (`boundaryFourierRight_eq`,
`boundaryFourierRightInv_eq`), and every property of `F` on a class stable under `R` passes to the
right transform; `R Fⱼ R = F_{n+1−j}` in the right form (`rightLeftFun_slotFourier`) turns
`F = F₁ ∘ ⋯ ∘ Fₙ` (`boundaryFourier_eq_tailFourier`) into `φF = φF_m ∘ ⋯ ∘ F₁`. Reversion alone
exchanges `Fⱼ` with its right form in the same slot (`reverseFun_slotFourier`), which gives the slot
inversion from `slotInverse_slotFourier`. The multiplication formulas are Fubini
(`integral_cliffordCoordMul_boundaryFourier_eq`) with the symmetry `E(t, x) = E(x, t)` of the
kernel on `x₀ = 0`, the second one transported by `R`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordCoordMulCLM n
local notation "ℜ" => reverseCoordEquiv n

/-! ## Reversion in coordinates -/

theorem reverseCoordEquiv_coordinates (a : EuclideanCliffordAlgebra n) :
    ℜ (𝔈 a) = 𝔈 (reverse a) := by
  show 𝔈 (reverse ((𝔈).symm (𝔈 a))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem reverseCoordEquiv_reverseCoordEquiv (a : EuclideanCliffordCoordinates n) :
    ℜ (ℜ a) = a := by
  obtain ⟨a, rfl⟩ := (𝔈).surjective a
  rw [reverseCoordEquiv_coordinates, reverseCoordEquiv_coordinates, reverse_reverse]

/-- Reversion reverses products: `(ab)~ = b̃ ã`. -/
theorem reverseCoordEquiv_cliffordCoordMul (a b : EuclideanCliffordCoordinates n) :
    ℜ (𝕄 a b) = 𝕄 (ℜ b) (ℜ a) := by
  obtain ⟨a, rfl⟩ := (𝔈).surjective a
  obtain ⟨b, rfl⟩ := (𝔈).surjective b
  rw [← euclideanCliffordCoordinateEquiv_mul, reverseCoordEquiv_coordinates,
    reverseCoordEquiv_coordinates, reverseCoordEquiv_coordinates, reverse.map_mul,
    euclideanCliffordCoordinateEquiv_mul]

/-- `exp(a eⱼ)~ = exp(a eⱼ)`. -/
theorem reverse_expFactor (a : ℝ) (j : Fin n) : reverse (expFactor a j) = expFactor a j := by
  simp only [expFactor, map_add, map_smul, reverse.map_one, reverse_ι]

/-- Reversion reverses the order of the kernel `∏_{j ∈ L} exp(sⱼtⱼeⱼ)`. -/
theorem reverse_cliffordExpProduct (s : EuclideanPoint n) (L : List (Fin n))
    (t : EuclideanPoint n) :
    reverse (cliffordExpProduct s L t) = cliffordExpProduct s L.reverse t := by
  induction L with
  | nil => simp [cliffordExpProduct, reverse.map_one]
  | cons j L ih =>
    rw [cliffordExpProduct_cons, reverse.map_mul, ih, cliffordExpFactor_eq_expFactor,
      reverse_expFactor, List.reverse_cons]
    simp [cliffordExpProduct, List.map_append, List.prod_append, cliffordExpFactor_eq_expFactor]

/-- The automorphism `eⱼ ↦ eₙ₊₁₋ⱼ` commutes with reversion. -/
theorem indexRevAlgEquiv_reverse (a : EuclideanCliffordAlgebra n) :
    indexRevAlgEquiv n (reverse a) = reverse (indexRevAlgEquiv n a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp [reverse.commutes]
  | ι v => simp [indexRevAlgEquiv_ι, reverse_ι]
  | mul a b ha hb => simp [reverse.map_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

theorem indexRevCoord_reverseCoordEquiv (a : EuclideanCliffordCoordinates n) :
    indexRevCoord n (ℜ a) = ℜ (indexRevCoord n a) := by
  obtain ⟨a, rfl⟩ := (𝔈).surjective a
  rw [reverseCoordEquiv_coordinates, indexRevCoord_coordinates, indexRevCoord_coordinates,
    reverseCoordEquiv_coordinates, indexRevAlgEquiv_reverse]

/-- `exp(a eⱼ) ↦ exp(a eₙ₊₁₋ⱼ)` under `ρ`. -/
theorem indexRevAlgEquiv_expFactor (a : ℝ) (j : Fin n) :
    indexRevAlgEquiv n (expFactor a j) = expFactor a (Fin.rev j) := by
  simp only [expFactor, map_add, map_smul, map_one, indexRevAlgEquiv_ι,
    pointReverse_standardBasisVector]

/-! ## The exchange of the two sides -/

/-- `w ↦ (x ↦ (ρ w(xₙ, …, x₁))~)`, reversion after the change of variables `indexRevFun`: the
involution exchanging the left and the right hypercomplex Fourier transforms. -/
def rightLeftFun (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun x => ℜ (indexRevFun w x)

@[simp]
theorem rightLeftFun_rightLeftFun (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    rightLeftFun (rightLeftFun w) = w := by
  funext x
  simp only [rightLeftFun, indexRevFun, pointReverse_pointReverse, indexRevCoord_reverseCoordEquiv,
    indexRevCoord_indexRevCoord, reverseCoordEquiv_reverseCoordEquiv]

theorem rightLeftFun_injective : Function.Injective (rightLeftFun (n := n)) := fun v w h => by
  rw [← rightLeftFun_rightLeftFun v, h, rightLeftFun_rightLeftFun]

theorem rightLeftFun_sub (u v : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    rightLeftFun (u - v) = rightLeftFun u - rightLeftFun v := by
  funext x; simp [rightLeftFun, indexRevFun, map_sub]

theorem continuous_rightLeftFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Continuous w) : Continuous (rightLeftFun w) :=
  (ℜ).continuous.comp (continuous_indexRevFun hw)

theorem integrable_rightLeftFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Integrable w) : Integrable (rightLeftFun w) :=
  (ℜ).toContinuousLinearMap.integrable_comp (integrable_indexRevFun hw)

theorem contDiff_rightLeftFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (rightLeftFun w) :=
  (ℜ).contDiff.comp (contDiff_indexRevFun hw)

theorem hasCompactSupport_rightLeftFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hs : HasCompactSupport w) : HasCompactSupport (rightLeftFun w) :=
  (hasCompactSupport_indexRevFun hs).comp_left (map_zero ℜ)

/-- `R` is bounded for the seminorms of `S_(r)(ℝⁿ; A)`, in particular keeps the class. -/
theorem isSeminormBounded_rightLeftFun : IsSeminormBounded (rightLeftFun (n := n)) := by
  have h := (isSeminormBounded_clm_comp_coordReflect (ℜ).toContinuousLinearMap ∅).comp
    isSeminormBounded_indexRevFun
  convert h using 2 with w
  funext x
  simp [rightLeftFun, coordReflect_empty]

theorem IsRapidlyDecreasing.rightLeftFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : IsRapidlyDecreasing w) : IsRapidlyDecreasing (rightLeftFun w) :=
  isSeminormBounded_rightLeftFun.1 w hw

/-! ## The right transforms with the kernels `∏ exp(sⱼtⱼeⱼ)` -/

/-- The right transform with the kernel `∏_{j ∈ L} exp(sⱼtⱼeⱼ)`, the product ordered by `L`:
`∫ w(s) ∏_{j ∈ L} exp(sⱼtⱼeⱼ) ds`. -/
def kernelTransformRight (L : List (Fin n))
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) (t : EuclideanPoint n) :
    EuclideanCliffordCoordinates n :=
  ∫ s, 𝕄 (w s) (𝔈 (cliffordExpProduct s L t))

/-- **`R` exchanges the left and the right transforms**, the order of the kernel becoming
`(L.map rev).reverse`. -/
theorem rightLeftFun_kernelTransform (L : List (Fin n))
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    rightLeftFun (kernelTransform L (rightLeftFun w)) =
      kernelTransformRight (L.map Fin.rev).reverse w := by
  funext t
  simp only [rightLeftFun, indexRevFun, kernelTransform, kernelTransformRight]
  rw [← (indexRevCoord n).integral_comp_comm, ← (ℜ).integral_comp_comm,
    ← integral_comp_pointReverse (fun s => 𝕄 (w s)
      (𝔈 (cliffordExpProduct s (L.map Fin.rev).reverse t)))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [indexRevCoord_cliffordCoordMul, reverseCoordEquiv_cliffordCoordMul,
    indexRevCoord_coordinates, reverseCoordEquiv_coordinates, indexRevAlgEquiv_cliffordExpProduct,
    reverse_cliffordExpProduct, pointReverse_pointReverse, indexRevCoord_reverseCoordEquiv,
    indexRevCoord_indexRevCoord, reverseCoordEquiv_reverseCoordEquiv]

/-! ## The right transform and its inverse -/

/-- **The right hypercomplex Fourier transform** [BDS82, 30.5, p. 247], in coordinates:
`φF(x) = ∫ φ(t) exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) dt = ∫ φ(t) E(t, x) dt`. -/
def boundaryFourierRight (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (x : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ∫ t, 𝕄 (w t) (𝔈 (cliffordExpBoundary t x))

/-- **The inverse right transform**: `φF⁻¹(t) = (2π)⁻ⁿ ∫ φ(x) exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) dx`,
the kernel of `F⁻¹` [BDS82, 30.4, p. 247] on the right. -/
def boundaryFourierRightInv (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ((2 * Real.pi) ^ n)⁻¹ •
    ∫ x, 𝕄 (w x) (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))

theorem boundaryFourierRight_eq_kernelTransformRight
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    boundaryFourierRight w = kernelTransformRight (List.finRange n) w := rfl

/-- **`φF = R F R φ`**: the right transform is the left one conjugated by the involution `R`. -/
theorem boundaryFourierRight_eq (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    boundaryFourierRight w = rightLeftFun (boundaryFourier (rightLeftFun w)) := by
  rw [boundaryFourier_eq_kernelTransform, rightLeftFun_kernelTransform, finRange_map_rev,
    List.reverse_reverse]
  rfl

theorem rightLeftFun_boundaryFourier (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    rightLeftFun (boundaryFourier w) = boundaryFourierRight (rightLeftFun w) := by
  rw [boundaryFourierRight_eq, rightLeftFun_rightLeftFun]

/-- **`φF⁻¹ = R F⁻¹ R φ`**. -/
theorem boundaryFourierRightInv_eq (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    boundaryFourierRightInv w = rightLeftFun (boundaryFourierInv (rightLeftFun w)) := by
  funext t
  have h := congrFun (rightLeftFun_kernelTransform (List.finRange n).reverse w) (-t)
  rw [finRange_reverse_map_rev] at h
  rw [boundaryFourierRightInv]
  simp_rw [cliffordExpProduct_comm (-t)]
  change _ • kernelTransformRight (List.finRange n).reverse w (-t) = _
  rw [← h]
  show _ = ℜ (indexRevCoord n (boundaryFourierInv (rightLeftFun w) (pointReverse t)))
  rw [boundaryFourierInv_eq_kernelTransform, map_smul, map_smul, ← pointReverse_neg]
  rfl

theorem rightLeftFun_boundaryFourierInv (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    rightLeftFun (boundaryFourierInv w) = boundaryFourierRightInv (rightLeftFun w) := by
  rw [boundaryFourierRightInv_eq, rightLeftFun_rightLeftFun]

/-! ## Inversion -/

/-- **Inversion of the right transform for test functions** [BDS82, 30.5, p. 247; 30.4]:
`(φF)F⁻¹ = φ` for `φ` smooth with compact support. -/
theorem boundaryFourierRightInv_boundaryFourierRight
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w) :
    boundaryFourierRightInv (boundaryFourierRight w) = w := by
  rw [boundaryFourierRightInv_eq, boundaryFourierRight_eq, rightLeftFun_rightLeftFun,
    boundaryFourierInv_boundaryFourier (contDiff_rightLeftFun hw)
      (hasCompactSupport_rightLeftFun hs), rightLeftFun_rightLeftFun]

/-- **The other order for test functions**: `(φF⁻¹)F = φ` for `φ` smooth with compact support. -/
theorem boundaryFourierRight_boundaryFourierRightInv
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w) :
    boundaryFourierRight (boundaryFourierRightInv w) = w := by
  rw [boundaryFourierRightInv_eq, boundaryFourierRight_eq, rightLeftFun_rightLeftFun,
    boundaryFourier_boundaryFourierInv (contDiff_rightLeftFun hw)
      (hasCompactSupport_rightLeftFun hs), rightLeftFun_rightLeftFun]

/-- **Inversion on `L¹`**: `(wF)F⁻¹ = w` for `w` continuous and integrable with `wF` integrable. -/
theorem boundaryFourierRightInv_boundaryFourierRight_of_integrable
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hwi : Integrable w) (hFi : Integrable (boundaryFourierRight w)) :
    boundaryFourierRightInv (boundaryFourierRight w) = w := by
  have hFi' : Integrable (boundaryFourier (rightLeftFun w)) := by
    have h := integrable_rightLeftFun hFi
    rwa [boundaryFourierRight_eq, rightLeftFun_rightLeftFun] at h
  rw [boundaryFourierRightInv_eq, boundaryFourierRight_eq, rightLeftFun_rightLeftFun,
    boundaryFourierInv_boundaryFourier_of_integrable (continuous_rightLeftFun hw)
      (integrable_rightLeftFun hwi) hFi', rightLeftFun_rightLeftFun]

/-- **Inversion on `L¹`, the other order**: `(wF⁻¹)F = w` for `w` continuous and integrable with
`wF⁻¹` integrable. -/
theorem boundaryFourierRight_boundaryFourierRightInv_of_integrable
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hwi : Integrable w) (hFi : Integrable (boundaryFourierRightInv w)) :
    boundaryFourierRight (boundaryFourierRightInv w) = w := by
  have hFi' : Integrable (boundaryFourierInv (rightLeftFun w)) := by
    have h := integrable_rightLeftFun hFi
    rwa [boundaryFourierRightInv_eq, rightLeftFun_rightLeftFun] at h
  rw [boundaryFourierRightInv_eq, boundaryFourierRight_eq, rightLeftFun_rightLeftFun,
    boundaryFourier_boundaryFourierInv_of_integrable (continuous_rightLeftFun hw)
      (integrable_rightLeftFun hwi) hFi', rightLeftFun_rightLeftFun]

/-! ## The class `S_(1)(ℝⁿ; A)` -/

/-- **The right transform maps `S_(1)(ℝⁿ; A)` into itself** [BDS82, 30.5, p. 247]. -/
theorem IsRapidlyDecreasing.boundaryFourierRight
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    IsRapidlyDecreasing (CliffordAnalysis.boundaryFourierRight w) := by
  rw [boundaryFourierRight_eq]
  exact hw.rightLeftFun.boundaryFourier.rightLeftFun

theorem IsRapidlyDecreasing.boundaryFourierRightInv
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    IsRapidlyDecreasing (CliffordAnalysis.boundaryFourierRightInv w) := by
  rw [boundaryFourierRightInv_eq]
  exact hw.rightLeftFun.boundaryFourierInv.rightLeftFun

theorem IsRapidlyDecreasing.boundaryFourierRightInv_boundaryFourierRight
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    CliffordAnalysis.boundaryFourierRightInv (CliffordAnalysis.boundaryFourierRight w) = w := by
  rw [boundaryFourierRightInv_eq, boundaryFourierRight_eq, rightLeftFun_rightLeftFun,
    hw.rightLeftFun.boundaryFourierInv_boundaryFourier, rightLeftFun_rightLeftFun]

theorem IsRapidlyDecreasing.boundaryFourierRight_boundaryFourierRightInv
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    CliffordAnalysis.boundaryFourierRight (CliffordAnalysis.boundaryFourierRightInv w) = w := by
  rw [boundaryFourierRightInv_eq, boundaryFourierRight_eq, rightLeftFun_rightLeftFun,
    hw.rightLeftFun.boundaryFourier_boundaryFourierInv, rightLeftFun_rightLeftFun]

/-- **The right transform is a bijection of `S_(1)(ℝⁿ; A)` with inverse `F⁻¹`** [BDS82, 30.5,
p. 247], the algebraic half of "`F` is a topological automorphism of `S_(1)(ℝᵐ; A)`". -/
theorem bijOn_boundaryFourierRight_isRapidlyDecreasing :
    BijOn (boundaryFourierRight (n := n)) {w | IsRapidlyDecreasing w}
      {w | IsRapidlyDecreasing w} :=
  InvOn.bijOn (f' := boundaryFourierRightInv)
    ⟨fun _ hw => IsRapidlyDecreasing.boundaryFourierRightInv_boundaryFourierRight hw,
      fun _ hw => IsRapidlyDecreasing.boundaryFourierRight_boundaryFourierRightInv hw⟩
    (fun _ hw => IsRapidlyDecreasing.boundaryFourierRight hw)
    (fun _ hw => IsRapidlyDecreasing.boundaryFourierRightInv hw)

/-- **The right transform as a bijection of `S_(1)(ℝⁿ; A)`** [BDS82, 30.5, p. 247]. -/
def rapidlyDecreasingFourierRightEquiv (n : ℕ) :
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n // IsRapidlyDecreasing w} ≃
      {w : EuclideanPoint n → EuclideanCliffordCoordinates n // IsRapidlyDecreasing w} where
  toFun w := ⟨boundaryFourierRight w.1, w.2.boundaryFourierRight⟩
  invFun w := ⟨boundaryFourierRightInv w.1, w.2.boundaryFourierRightInv⟩
  left_inv w := Subtype.ext w.2.boundaryFourierRightInv_boundaryFourierRight
  right_inv w := Subtype.ext w.2.boundaryFourierRight_boundaryFourierRightInv

/-! ## Continuity -/

theorem isSeminormBounded_boundaryFourierRight :
    IsSeminormBounded (boundaryFourierRight (n := n)) := by
  have h := isSeminormBounded_rightLeftFun.comp
    (isSeminormBounded_boundaryFourier.comp isSeminormBounded_rightLeftFun (n := n))
  convert h using 1
  funext w
  exact boundaryFourierRight_eq w

theorem isSeminormBounded_boundaryFourierRightInv :
    IsSeminormBounded (boundaryFourierRightInv (n := n)) := by
  have h := isSeminormBounded_rightLeftFun.comp
    (isSeminormBounded_boundaryFourierInv.comp isSeminormBounded_rightLeftFun (n := n))
  convert h using 1
  funext w
  exact boundaryFourierRightInv_eq w

theorem boundaryFourierRight_sub {u v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Integrable u) (hv : Integrable v) :
    boundaryFourierRight (u - v) = boundaryFourierRight u - boundaryFourierRight v := by
  simp only [boundaryFourierRight_eq, rightLeftFun_sub,
    boundaryFourier_sub (integrable_rightLeftFun hu) (integrable_rightLeftFun hv)]

theorem boundaryFourierRightInv_sub {u v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Integrable u) (hv : Integrable v) :
    boundaryFourierRightInv (u - v) = boundaryFourierRightInv u - boundaryFourierRightInv v := by
  simp only [boundaryFourierRightInv_eq, rightLeftFun_sub,
    boundaryFourierInv_sub (integrable_rightLeftFun hu) (integrable_rightLeftFun hv)]

/-- **The right transform is continuous on `S_(1)(ℝⁿ; A)`** [BDS82, 30.5, p. 247; 5.2, p. 32]:
for every `k` there are `k'` and `C` with `p_k(wF) ≤ C p_{k'}(w)` for all `w`. -/
theorem exists_rapidlyDecreasingSeminorm_boundaryFourierRight_le (k : ℕ) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n,
      IsRapidlyDecreasing w →
        rapidlyDecreasingSeminorm k (boundaryFourierRight w) ≤
          C * rapidlyDecreasingSeminorm k' w :=
  isSeminormBounded_boundaryFourierRight.exists_rapidlyDecreasingSeminorm_le k

/-- For every `k` there are `k'` and `C` with `p_k(wF⁻¹) ≤ C p_{k'}(w)` for all `w`. -/
theorem exists_rapidlyDecreasingSeminorm_boundaryFourierRightInv_le (k : ℕ) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n,
      IsRapidlyDecreasing w →
        rapidlyDecreasingSeminorm k (boundaryFourierRightInv w) ≤
          C * rapidlyDecreasingSeminorm k' w :=
  isSeminormBounded_boundaryFourierRightInv.exists_rapidlyDecreasingSeminorm_le k

/-- **The continuity of the right transform** [BDS82, 30.5, p. 247]: if `p_k(w_m − w) → 0` for
every seminorm `p_k` of 5.2, then `p_k(w_m F − w F) → 0` for every `k`. -/
theorem tendsto_rapidlyDecreasingSeminorm_boundaryFourierRight_sub {ι : Type*} {l : Filter ι}
    {w : ι → EuclideanPoint n → EuclideanCliffordCoordinates n}
    {w₀ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ∀ m, IsRapidlyDecreasing (w m)) (hw₀ : IsRapidlyDecreasing w₀)
    (h : ∀ k, Tendsto (fun m => rapidlyDecreasingSeminorm k (w m - w₀)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k
      (boundaryFourierRight (w m) - boundaryFourierRight w₀)) l (𝓝 0) :=
  isSeminormBounded_boundaryFourierRight.tendsto_rapidlyDecreasingSeminorm_sub
    (fun _ _ hu hv => boundaryFourierRight_sub hu.integrable hv.integrable) hw hw₀ h k

/-- The continuity of the inverse right transform. -/
theorem tendsto_rapidlyDecreasingSeminorm_boundaryFourierRightInv_sub {ι : Type*}
    {l : Filter ι} {w : ι → EuclideanPoint n → EuclideanCliffordCoordinates n}
    {w₀ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ∀ m, IsRapidlyDecreasing (w m)) (hw₀ : IsRapidlyDecreasing w₀)
    (h : ∀ k, Tendsto (fun m => rapidlyDecreasingSeminorm k (w m - w₀)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k
      (boundaryFourierRightInv (w m) - boundaryFourierRightInv w₀)) l (𝓝 0) :=
  isSeminormBounded_boundaryFourierRightInv.tendsto_rapidlyDecreasingSeminorm_sub
    (fun _ _ hu hv => boundaryFourierRightInv_sub hu.integrable hv.integrable) hw hw₀ h k

/-! ## The one-variable right transforms -/

/-- **The right transform in the slot `j`** [BDS82, 30.5, p. 247]:
`φFⱼ(x) = ∫ φ(x₁, …, r, …, xₙ) exp(r xⱼ eⱼ) dr`. -/
def slotFourierRight (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (x : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ∫ r : ℝ, 𝕄 (w (Function.update x j r)) (𝔈 (expFactor (r * x j) j))

/-- The inverse right transform in the slot `j`:
`φFⱼ⁻¹(t) = (2π)⁻¹ ∫ φ(t₁, …, y, …, tₙ) exp(−tⱼ y eⱼ) dy`. -/
def slotInverseRight (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  (2 * Real.pi)⁻¹ • ∫ y : ℝ, 𝕄 (w (Function.update t j y)) (𝔈 (expFactor (-(y * t j)) j))

/-- Reversion of the values, `w ↦ (x ↦ w(x)~)`. -/
def reverseFun (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun x => ℜ (w x)

@[simp]
theorem reverseFun_reverseFun (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    reverseFun (reverseFun w) = w := by
  funext x; simp [reverseFun, reverseCoordEquiv_reverseCoordEquiv]

/-- **Reversion exchanges `Fⱼ` and its right form in the same slot**. -/
theorem reverseFun_slotFourier (j : Fin n)
    (u : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    reverseFun (slotFourier j u) = slotFourierRight j (reverseFun u) := by
  funext x
  simp only [reverseFun, slotFourier, slotFourierRight]
  rw [← (ℜ).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [reverseCoordEquiv_cliffordCoordMul, reverseCoordEquiv_coordinates, reverse_expFactor]

theorem reverseFun_slotInverse (j : Fin n)
    (u : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    reverseFun (slotInverse j u) = slotInverseRight j (reverseFun u) := by
  funext t
  simp only [reverseFun, slotInverse, slotInverseRight, map_smul]
  rw [← (ℜ).integral_comp_comm]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [reverseCoordEquiv_cliffordCoordMul, reverseCoordEquiv_coordinates, reverse_expFactor]

theorem cosTransform_reverseCoordEquiv (f : ℝ → EuclideanCliffordCoordinates n) :
    cosTransform (fun r => ℜ (f r)) = fun x => ℜ (cosTransform f x) := by
  funext x
  simp only [cosTransform, ← map_smul]
  exact (ℜ).integral_comp_comm _

theorem sinTransform_reverseCoordEquiv (f : ℝ → EuclideanCliffordCoordinates n) :
    sinTransform (fun r => ℜ (f r)) = fun x => ℜ (sinTransform f x) := by
  funext x
  simp only [sinTransform, ← map_smul]
  exact (ℜ).integral_comp_comm _

/-- **Inversion of the right transform in the slot `j`** [BDS82, 30.5, p. 247; 30.3, p. 246]:
`(φFⱼ)Fⱼ⁻¹ = φ` at `t` when the line `s ↦ φ(t₁, …, s, …, tₙ)` is continuous and integrable with
integrable cosine and sine transforms. -/
theorem slotInverseRight_slotFourierRight (j : Fin n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    {t : EuclideanPoint n} (hc : Continuous fun r => w (Function.update t j r))
    (hw : Integrable fun r => w (Function.update t j r))
    (hC : Integrable (cosTransform fun r => w (Function.update t j r)))
    (hS : Integrable (sinTransform fun r => w (Function.update t j r))) :
    slotInverseRight j (slotFourierRight j w) t = w t := by
  have h := slotInverse_slotFourier j (u := reverseFun w) (t := t) ((ℜ).continuous.comp hc)
    ((ℜ).toContinuousLinearMap.integrable_comp hw)
    (by rw [show (fun r => reverseFun w (Function.update t j r)) =
          fun r => ℜ (w (Function.update t j r)) from rfl, cosTransform_reverseCoordEquiv]
        exact (ℜ).toContinuousLinearMap.integrable_comp hC)
    (by rw [show (fun r => reverseFun w (Function.update t j r)) =
          fun r => ℜ (w (Function.update t j r)) from rfl, sinTransform_reverseCoordEquiv]
        exact (ℜ).toContinuousLinearMap.integrable_comp hS)
  have h2 := congrFun (reverseFun_slotInverse j (slotFourier j (reverseFun w))) t
  rw [reverseFun_slotFourier, reverseFun_reverseFun] at h2
  rw [← h2, reverseFun, h]
  exact reverseCoordEquiv_reverseCoordEquiv _

theorem pointReverse_update (x : EuclideanPoint n) (j : Fin n) (r : ℝ) :
    pointReverse (Function.update x (Fin.rev j) r) = Function.update (pointReverse x) j r := by
  funext i
  by_cases h : i = j
  · subst h; simp [pointReverse]
  · have h' : Fin.rev i ≠ Fin.rev j := fun e => h (Fin.rev_injective e)
    simp [pointReverse, Function.update_of_ne h, Function.update_of_ne h']

/-- **`R Fⱼ R` is the right transform in the slot `n + 1 − j`**. -/
theorem rightLeftFun_slotFourier (j : Fin n)
    (u : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    rightLeftFun (slotFourier j u) = slotFourierRight (Fin.rev j) (rightLeftFun u) := by
  funext x
  simp only [rightLeftFun, indexRevFun, slotFourier, slotFourierRight]
  rw [← (indexRevCoord n).integral_comp_comm, ← (ℜ).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  beta_reduce
  rw [pointReverse_update]
  simp only [indexRevCoord_cliffordCoordMul, reverseCoordEquiv_cliffordCoordMul,
    indexRevCoord_coordinates, indexRevAlgEquiv_expFactor, reverseCoordEquiv_coordinates,
    reverse_expFactor]
  rfl

/-- **The composite `φF₁ ∘ ⋯ ∘ F_d`** of the right one-variable transforms, `F₁` applied first:
`iterFourierRight (d + 1) φ = (iterFourierRight d φ)F_{d+1}`. -/
def iterFourierRight : (d : ℕ) → d ≤ n → (EuclideanPoint n → EuclideanCliffordCoordinates n) →
    EuclideanPoint n → EuclideanCliffordCoordinates n
  | 0, _, w => w
  | d + 1, hd, w => slotFourierRight ⟨d, by omega⟩ (iterFourierRight d (by omega) w)

theorem rightLeftFun_tailFourier (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    ∀ (d : ℕ) (hd : d ≤ n),
      rightLeftFun (tailFourier d hd (rightLeftFun w)) = iterFourierRight d hd w
  | 0, _ => rightLeftFun_rightLeftFun w
  | d + 1, hd => by
    have ih := rightLeftFun_tailFourier w d (by omega)
    have hj : Fin.rev (⟨n - (d + 1), by omega⟩ : Fin n) = ⟨d, by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    rw [tailFourier, rightLeftFun_slotFourier, ih, hj]
    rfl

/-- **`φF = φF_m ∘ ⋯ ∘ F₁`** [BDS82, 30.5, p. 247]: for `φ` continuous with compact support the
right transform is the composite of the right one-variable transforms, `F₁` applied first. -/
theorem boundaryFourierRight_eq_iterFourierRight
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hs : HasCompactSupport w) : boundaryFourierRight w = iterFourierRight n le_rfl w := by
  rw [boundaryFourierRight_eq, boundaryFourier_eq_tailFourier (continuous_rightLeftFun hw)
    (hasCompactSupport_rightLeftFun hs), rightLeftFun_tailFourier]

/-! ## The multiplication formulas behind 30.6 -/

/-- **`∫ g Fφ = ∫ gF φ`** [BDS82, 30.6 (ii), p. 247], for `g` and `φ` continuous and integrable:
the transform `⟨SF, φ⟩ = ⟨S, Fφ⟩` of a right distribution extends that of functions. -/
theorem integral_mul_boundaryFourier
    {G w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hGc : Continuous G)
    (hGi : Integrable G) (hw : Continuous w) (hwi : Integrable w) :
    ∫ x, 𝕄 (G x) (boundaryFourier w x) = ∫ s, 𝕄 (boundaryFourierRight G s) (w s) := by
  rw [integral_cliffordCoordMul_boundaryFourier_eq hGc hGi hw hwi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [boundaryFourierRight, cliffordExpBoundary]
  simp_rw [cliffordExpProduct_comm s]

/-- `∫ Rf Rg = (ρ ∫ g f)~`. -/
theorem integral_cliffordCoordMul_rightLeftFun
    (f g : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    ∫ x, 𝕄 (rightLeftFun f x) (rightLeftFun g x) = ℜ (indexRevCoord n (∫ x, 𝕄 (g x) (f x))) := by
  rw [← (indexRevCoord n).integral_comp_comm, ← (ℜ).integral_comp_comm,
    ← integral_comp_pointReverse (fun x => 𝕄 (rightLeftFun f x) (rightLeftFun g x))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [rightLeftFun, indexRevFun, pointReverse_pointReverse, indexRevCoord_cliffordCoordMul,
    reverseCoordEquiv_cliffordCoordMul]

/-- **`∫ φF g = ∫ φ Fg`** [BDS82, 30.6 (i), p. 247], for `φ` and `g` continuous and integrable:
the transform `⟨FT, φ⟩ = ⟨T, φF⟩` of a left distribution extends that of functions. -/
theorem integral_boundaryFourierRight_mul
    {w G : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hwi : Integrable w) (hGc : Continuous G) (hGi : Integrable G) :
    ∫ x, 𝕄 (boundaryFourierRight w x) (G x) = ∫ t, 𝕄 (w t) (boundaryFourier G t) := by
  refine (indexRevCoord n).injective ((ℜ).injective ?_)
  have hR : rightLeftFun (boundaryFourierRight w) = boundaryFourier (rightLeftFun w) := by
    rw [boundaryFourierRight_eq, rightLeftFun_rightLeftFun]
  rw [← integral_cliffordCoordMul_rightLeftFun, ← integral_cliffordCoordMul_rightLeftFun, hR,
    integral_mul_boundaryFourier (continuous_rightLeftFun hGc) (integrable_rightLeftFun hGi)
      (continuous_rightLeftFun hw) (integrable_rightLeftFun hwi), ← rightLeftFun_boundaryFourier]

end CliffordAnalysis
