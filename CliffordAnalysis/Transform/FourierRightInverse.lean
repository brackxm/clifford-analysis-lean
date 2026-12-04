/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierInverse

/-!
# The hypercomplex Fourier transform inverts its inverse

[BDS82, 30.4, p. 247]. With `Fφ(x) = ∫ exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) φ(t) dt` (`boundaryFourier`) and

`F⁻¹ψ(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) ψ(x) dx`   (`boundaryFourierInv`),

the composite `F_m⁻¹ ∘ ⋯ ∘ F₁⁻¹` of the one-variable inverses of 30.3 written as one integral,
`Transform/FourierInverse.lean` proves `F⁻¹ F φ = φ` for test functions
(`boundaryFourier_inversion`, restated as `boundaryFourierInv_boundaryFourier`). This module
proves the other half of the inversion of 30.4 on the same class: for `ψ` smooth with compact
support,

`F(F⁻¹ψ) = ψ`   (`boundaryFourier_boundaryFourierInv`, `boundaryFourier_inversion_symm`),

so every test function is a hypercomplex Fourier transform and `F⁻¹` is injective on test
functions (`eq_of_boundaryFourierInv_eq`). `F⁻¹ψ` is continuous and decreases rapidly
(`continuous_boundaryFourierInv`, `exists_prod_abs_mul_norm_boundaryFourierInv_le`).

Not covered here: `F F⁻¹ = id` holds in this module for test functions; the inversion on the
source's class `S_(r)(ℝᵐ; A)` and on `L¹`, and with it the existence half of [BDS82, 30.11,
pp. 249–250], are `Transform/FourierSchwartz.lean` and
`Transform/FourierPaleyWienerExistence.lean`; the continuity of `F` and `F⁻¹` ("topological
automorphism") is `Transform/FourierSchwartzContinuity.lean`.

## The argument

Not the source's composition of the one-variable automorphisms `F_j` of 30.3, but a symmetry
exchanging `F` and `F⁻¹`. Reversing the order of the coordinates, `x ↦ (xₙ, …, x₁)`
(`pointReverse`), is an isometry of the quadratic form; it induces the algebra automorphism
`ρ : eⱼ ↦ eₙ₊₁₋ⱼ` (`indexRevAlgEquiv`), with `ρ(exp(sⱼtⱼeⱼ)) = exp(sⱼtⱼeₙ₊₁₋ⱼ)`. The change of
variables `w ↦ ρ ∘ w ∘ reverse` (`indexRevFun`, an involution) turns the transform with the kernel
`∏_{j ∈ L} exp(sⱼtⱼeⱼ)` (`kernelTransform`) into the one with the order of `L` reversed
(`indexRevFun_kernelTransform`); `F⁻¹` is `(2π)⁻ⁿ` times the reversed-order transform at `−t`
(`boundaryFourierInv_eq_kernelTransform`). Hence, for every `w`, with no integrability needed,

`ρ(F F⁻¹ w)(xₙ, …, x₁) = F⁻¹ F (ρw(xₙ, …, x₁))`
(`indexRevFun_boundaryFourier_boundaryFourierInv`),

and the two halves of the inversion are equivalent on any class stable under the change
(`boundaryFourier_boundaryFourierInv_of`, `boundaryFourierInv_boundaryFourier_of`). Likewise
`F⁻¹ψ(t) = (2π)⁻ⁿ ρ(F(ρψ(xₙ, …, x₁))(−tₙ, …, −t₁))` (`boundaryFourierInv_apply_eq`), from which
the decay of `F⁻¹ψ` is that of `F` (`exists_prod_abs_mul_norm_boundaryFourier_le`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n

/-! ## Reversing the order of the coordinates -/

/-- The point with its coordinates in the reverse order, `(x₁, …, xₙ) ↦ (xₙ, …, x₁)`. -/
def pointReverse (x : EuclideanPoint n) : EuclideanPoint n :=
  fun j => x (Fin.rev j)

@[simp]
theorem pointReverse_pointReverse (x : EuclideanPoint n) : pointReverse (pointReverse x) = x := by
  funext j; simp [pointReverse]

theorem pointReverse_neg (x : EuclideanPoint n) : pointReverse (-x) = -pointReverse x := rfl

theorem continuous_pointReverse : Continuous (pointReverse (n := n)) :=
  continuous_pi fun _ => continuous_apply _

/-- The reversal of coordinates as a homeomorphism. -/
def pointReverseHomeomorph (n : ℕ) : EuclideanPoint n ≃ₜ EuclideanPoint n where
  toFun := pointReverse
  invFun := pointReverse
  left_inv := pointReverse_pointReverse
  right_inv := pointReverse_pointReverse
  continuous_toFun := continuous_pointReverse
  continuous_invFun := continuous_pointReverse

/-- The reversal of coordinates as a measurable equivalence. -/
def pointReverseEquiv (n : ℕ) : EuclideanPoint n ≃ᵐ EuclideanPoint n :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) Fin.revPerm

theorem pointReverseEquiv_apply (x : EuclideanPoint n) :
    pointReverseEquiv n x = pointReverse x := by
  funext j
  simp [pointReverseEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
    pointReverse]

/-- `∫ f(xₙ, …, x₁) dx = ∫ f(x) dx`. -/
theorem integral_comp_pointReverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanPoint n → E) : ∫ y, f (pointReverse y) = ∫ x, f x := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm).integral_comp
    (pointReverseEquiv n).measurableEmbedding f
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm) = pointReverse :=
    funext pointReverseEquiv_apply
  rwa [he] at h

/-- The reversal of coordinates is an isometry of the Euclidean quadratic form. -/
def indexRevIsometry (n : ℕ) :
    (euclideanQuadraticForm n).IsometryEquiv (euclideanQuadraticForm n) where
  toLinearEquiv := LinearEquiv.funCongrLeft ℝ ℝ Fin.revPerm
  map_app' x := by
    simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply,
]
    exact Equiv.sum_comp Fin.revPerm (fun j => (-1 : ℝ) • (x j * x j))

/-- **The algebra automorphism `eⱼ ↦ eₙ₊₁₋ⱼ`** of the Clifford algebra, induced by the reversal of
the coordinates. -/
def indexRevAlgEquiv (n : ℕ) : EuclideanCliffordAlgebra n ≃ₐ[ℝ] EuclideanCliffordAlgebra n :=
  equivOfIsometry (indexRevIsometry n)

theorem indexRevAlgEquiv_ι (v : EuclideanPoint n) :
    indexRevAlgEquiv n (ι (euclideanQuadraticForm n) v) =
      ι (euclideanQuadraticForm n) (pointReverse v) := by
  simp only [indexRevAlgEquiv, equivOfIsometry_apply, map_apply_ι]
  rfl

theorem pointReverse_standardBasisVector (j : Fin n) :
    pointReverse (standardBasisVector j) = standardBasisVector (Fin.rev j) := by
  funext i
  simp only [pointReverse, standardBasisVector, Pi.single_apply, Fin.rev_eq_iff]

theorem indexRevAlgEquiv_indexRevAlgEquiv (a : EuclideanCliffordAlgebra n) :
    indexRevAlgEquiv n (indexRevAlgEquiv n a) = a := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [indexRevAlgEquiv_ι]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- `exp(tⱼxⱼeⱼ) ↦ exp(tⱼxⱼeₙ₊₁₋ⱼ)`. -/
theorem indexRevAlgEquiv_cliffordExpFactor (s : EuclideanPoint n) (j : Fin n)
    (x : EuclideanPoint n) :
    indexRevAlgEquiv n (cliffordExpFactor s j x) =
      cliffordExpFactor (pointReverse s) (Fin.rev j) (pointReverse x) := by
  simp only [cliffordExpFactor, map_add, map_smul, map_one, indexRevAlgEquiv_ι,
    pointReverse_standardBasisVector, pointReverse, Fin.rev_rev]

theorem indexRevAlgEquiv_cliffordExpProduct (s : EuclideanPoint n) (L : List (Fin n))
    (x : EuclideanPoint n) :
    indexRevAlgEquiv n (cliffordExpProduct s L x) =
      cliffordExpProduct (pointReverse s) (L.map Fin.rev) (pointReverse x) := by
  simp only [cliffordExpProduct, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  exact indexRevAlgEquiv_cliffordExpFactor s j x

theorem finRange_map_rev : (List.finRange n).map Fin.rev = (List.finRange n).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_reverse, List.length_finRange]
  ext
  simp only [Fin.val_rev, Fin.val_cast]
  omega

/-- The automorphism `eⱼ ↦ eₙ₊₁₋ⱼ` in coordinates. -/
def indexRevCoord (n : ℕ) :
    EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
  ((euclideanCliffordCoordinateEquiv n).symm ≪≫ₗ (indexRevAlgEquiv n).toLinearEquiv ≪≫ₗ
    euclideanCliffordCoordinateEquiv n).toContinuousLinearEquiv

theorem indexRevCoord_apply (a : EuclideanCliffordCoordinates n) :
    indexRevCoord n a = 𝔈 (indexRevAlgEquiv n ((𝔈).symm a)) := rfl

theorem indexRevCoord_coordinates (a : EuclideanCliffordAlgebra n) :
    indexRevCoord n (𝔈 a) = 𝔈 (indexRevAlgEquiv n a) := by
  rw [indexRevCoord_apply, LinearEquiv.symm_apply_apply]

theorem indexRevCoord_indexRevCoord (a : EuclideanCliffordCoordinates n) :
    indexRevCoord n (indexRevCoord n a) = a := by
  rw [indexRevCoord_apply, indexRevCoord_apply, LinearEquiv.symm_apply_apply,
    indexRevAlgEquiv_indexRevAlgEquiv, LinearEquiv.apply_symm_apply]

theorem indexRevCoord_cliffordCoordMul (a b : EuclideanCliffordCoordinates n) :
    indexRevCoord n (𝕄 a b) = 𝕄 (indexRevCoord n a) (indexRevCoord n b) := by
  simp only [indexRevCoord_apply, cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply,
    map_mul]

/-- `w ↦ (x ↦ ρ(w(xₙ, …, x₁)))`, `ρ` the automorphism `eⱼ ↦ eₙ₊₁₋ⱼ`: the change of variables that
exchanges the hypercomplex Fourier transform and its inverse. -/
def indexRevFun (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun x => indexRevCoord n (w (pointReverse x))

@[simp]
theorem indexRevFun_indexRevFun (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    indexRevFun (indexRevFun w) = w := by
  funext x; simp [indexRevFun, indexRevCoord_indexRevCoord]

theorem indexRevFun_injective :
    Function.Injective (indexRevFun (n := n)) := fun v w h => by
  rw [← indexRevFun_indexRevFun v, h, indexRevFun_indexRevFun]

theorem contDiff_indexRevFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (indexRevFun w) := by
  have hR : ContDiff ℝ ∞ (pointReverse (n := n)) := contDiff_pi.2 fun j => contDiff_apply _ _ _
  exact (indexRevCoord n).contDiff.comp (hw.comp hR)

theorem hasCompactSupport_indexRevFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hs : HasCompactSupport w) : HasCompactSupport (indexRevFun w) :=
  (hs.comp_homeomorph (pointReverseHomeomorph n)).comp_left (map_zero (indexRevCoord n))

/-! ## The transforms with the kernels `∏ exp(sⱼtⱼeⱼ)` -/

/-- The transform with the kernel `∏_{j ∈ L} exp(sⱼtⱼeⱼ)`, the product ordered by `L`:
`∫ ∏_{j ∈ L} exp(sⱼtⱼeⱼ) w(s) ds`. -/
def kernelTransform (L : List (Fin n)) (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ∫ s, 𝕄 (𝔈 (cliffordExpProduct s L t)) (w s)

theorem boundaryFourier_eq_kernelTransform
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    boundaryFourier w = kernelTransform (List.finRange n) w := rfl

theorem cliffordExpProduct_neg_neg (s : EuclideanPoint n) (L : List (Fin n))
    (t : EuclideanPoint n) : cliffordExpProduct (-s) L (-t) = cliffordExpProduct s L t := by
  simp only [cliffordExpProduct, cliffordExpFactor, Pi.neg_apply, neg_mul_neg]

/-- `K w(−t) = K(w(−·))(t)`. -/
theorem kernelTransform_neg (L : List (Fin n))
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) (t : EuclideanPoint n) :
    kernelTransform L w (-t) = kernelTransform L (fun s => w (-s)) t := by
  rw [kernelTransform, ← integral_neg_eq_self]
  simp only [kernelTransform, cliffordExpProduct_neg_neg]

theorem kernelTransform_smul (L : List (Fin n)) (c : ℝ)
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    kernelTransform L (c • w) = c • kernelTransform L w := by
  funext t
  simp only [kernelTransform, Pi.smul_apply, map_smul, integral_smul]

/-- **The change of variables `ρ(w(xₙ, …, x₁))` reverses the order of the kernel**:
`∏_{j ∈ L} exp(sⱼtⱼeⱼ)` becomes `∏_{j ∈ L} exp(sₙ₊₁₋ⱼtₙ₊₁₋ⱼeₙ₊₁₋ⱼ)`. -/
theorem indexRevFun_kernelTransform (L : List (Fin n))
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    indexRevFun (kernelTransform L w) = kernelTransform (L.map Fin.rev) (indexRevFun w) := by
  funext t
  simp only [indexRevFun, kernelTransform]
  rw [← (indexRevCoord n).integral_comp_comm,
    ← integral_comp_pointReverse (fun s => 𝕄 (𝔈 (cliffordExpProduct s (L.map Fin.rev) t))
      (indexRevCoord n (w (pointReverse s))))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [indexRevCoord_cliffordCoordMul, indexRevCoord_coordinates,
    indexRevAlgEquiv_cliffordExpProduct, pointReverse_pointReverse]

/-! ## The inverse transform -/

/-- **The inverse hypercomplex Fourier transform** [BDS82, 30.4, p. 247], in coordinates:
`F⁻¹ψ(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) ψ(x) dx`, the form of `boundaryFourier_inversion`.
-/
def boundaryFourierInv (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ((2 * Real.pi) ^ n)⁻¹ •
    ∫ x, 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (w x)

theorem boundaryFourierInv_eq_kernelTransform
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) (t : EuclideanPoint n) :
    boundaryFourierInv w t =
      ((2 * Real.pi) ^ n)⁻¹ • kernelTransform (List.finRange n).reverse w (-t) := by
  simp only [boundaryFourierInv, kernelTransform, cliffordExpProduct_comm (-t)]

/-- **`F⁻¹ F φ = φ` for a test function `φ`** [BDS82, 30.4, p. 247]: `boundaryFourier_inversion`. -/
theorem boundaryFourierInv_boundaryFourier
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    boundaryFourierInv (boundaryFourier u) = u :=
  funext fun t => boundaryFourier_inversion hu hs t

theorem finRange_reverse_map_rev :
    (List.finRange n).reverse.map Fin.rev = List.finRange n := by
  rw [List.map_reverse, finRange_map_rev, List.reverse_reverse]

theorem indexRevFun_smul_comp_neg (c : ℝ) (g : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    indexRevFun (c • fun t => g (-t)) = c • fun t => indexRevFun g (-t) := by
  funext t
  simp only [indexRevFun, Pi.smul_apply, map_smul, pointReverse_neg]

theorem boundaryFourierInv_eq_smul (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    boundaryFourierInv w =
      ((2 * Real.pi) ^ n)⁻¹ • fun t => kernelTransform (List.finRange n).reverse w (-t) :=
  funext fun t => boundaryFourierInv_eq_kernelTransform w t

/-- **The change of variables `ρ(w(xₙ, …, x₁))` exchanges `F F⁻¹` and `F⁻¹ F`**:
`F F⁻¹ w` and `F⁻¹ F` of the changed `w` correspond, for every `w`. -/
theorem indexRevFun_boundaryFourier_boundaryFourierInv
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    indexRevFun (boundaryFourier (boundaryFourierInv w)) =
      boundaryFourierInv (boundaryFourier (indexRevFun w)) := by
  rw [boundaryFourierInv_eq_smul, boundaryFourierInv_eq_smul, boundaryFourier_eq_kernelTransform,
    boundaryFourier_eq_kernelTransform, kernelTransform_smul]
  have h1 : kernelTransform (List.finRange n)
      (fun t => kernelTransform (List.finRange n).reverse w (-t)) =
      fun t =>
        kernelTransform (List.finRange n) (kernelTransform (List.finRange n).reverse w) (-t) :=
    funext fun t => (kernelTransform_neg _ _ t).symm
  rw [h1, indexRevFun_smul_comp_neg, indexRevFun_kernelTransform, indexRevFun_kernelTransform,
    finRange_map_rev, finRange_reverse_map_rev]

/-- **`F F⁻¹ = id` from `F⁻¹ F = id`**: `F F⁻¹ w = w` whenever `F⁻¹ F = id` at the changed
`ρ(w(xₙ, …, x₁))`. -/
theorem boundaryFourier_boundaryFourierInv_of
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (h : boundaryFourierInv (boundaryFourier (indexRevFun w)) = indexRevFun w) :
    boundaryFourier (boundaryFourierInv w) = w :=
  indexRevFun_injective (by rw [indexRevFun_boundaryFourier_boundaryFourierInv, h])

/-- **`F⁻¹ F = id` from `F F⁻¹ = id`**: `F⁻¹ F w = w` whenever `F F⁻¹ = id` at the changed
`ρ(w(xₙ, …, x₁))`. -/
theorem boundaryFourierInv_boundaryFourier_of
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (h : boundaryFourier (boundaryFourierInv (indexRevFun w)) = indexRevFun w) :
    boundaryFourierInv (boundaryFourier w) = w := by
  have h1 := indexRevFun_boundaryFourier_boundaryFourierInv (indexRevFun w)
  rw [indexRevFun_indexRevFun, h, indexRevFun_indexRevFun] at h1
  exact h1.symm

/-- **`F F⁻¹ ψ = ψ` for a test function `ψ`** [BDS82, 30.4, p. 247], the half of "`F` is a
topological automorphism" not in `boundaryFourier_inversion`: for `ψ` smooth with compact support,
`ψ = F(F⁻¹ψ)`, `F⁻¹ψ(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) ψ(x) dx`; in particular every
test function is a hypercomplex Fourier transform. -/
theorem boundaryFourier_boundaryFourierInv
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    boundaryFourier (boundaryFourierInv u) = u :=
  boundaryFourier_boundaryFourierInv_of
    (boundaryFourierInv_boundaryFourier (contDiff_indexRevFun hu)
      (hasCompactSupport_indexRevFun hs))

/-- **`F⁻¹` is injective on test functions**: `F⁻¹ψ = F⁻¹χ` gives `ψ = χ`. -/
theorem eq_of_boundaryFourierInv_eq {u v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) (hv : ContDiff ℝ ∞ v)
    (hvs : HasCompactSupport v) (h : boundaryFourierInv u = boundaryFourierInv v) : u = v := by
  rw [← boundaryFourier_boundaryFourierInv hu hus, h, boundaryFourier_boundaryFourierInv hv hvs]

/-- **Fourier inversion, the other order** [BDS82, 30.4, p. 247], written out: for `ψ` smooth with
compact support,
`ψ(x) = ∫ exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) [(2π)⁻ⁿ ∫ exp(−tₙyₙeₙ) ⋯ exp(−t₁y₁e₁) ψ(y) dy] dt`. -/
theorem boundaryFourier_inversion_symm {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (x : EuclideanPoint n) :
    ∫ t, 𝕄 (𝔈 (cliffordExpBoundary t x)) (((2 * Real.pi) ^ n)⁻¹ •
      ∫ y, 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse y)) (u y)) = u x :=
  congrFun (boundaryFourier_boundaryFourierInv hu hs) x

/-- **The inverse transform is the transform, conjugated by the reversal**:
`F⁻¹w(t) = (2π)⁻ⁿ ρ(F(ρw(xₙ, …, x₁))(−tₙ, …, −t₁))`, `ρ` the automorphism `eⱼ ↦ eₙ₊₁₋ⱼ`. -/
theorem boundaryFourierInv_eq_boundaryFourier
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    boundaryFourierInv w =
      indexRevFun (((2 * Real.pi) ^ n)⁻¹ • fun t => boundaryFourier (indexRevFun w) (-t)) := by
  refine indexRevFun_injective ?_
  rw [indexRevFun_indexRevFun, boundaryFourierInv_eq_smul, indexRevFun_smul_comp_neg,
    indexRevFun_kernelTransform, finRange_reverse_map_rev, boundaryFourier_eq_kernelTransform]

theorem boundaryFourierInv_apply_eq (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) :
    boundaryFourierInv w t = ((2 * Real.pi) ^ n)⁻¹ •
      indexRevCoord n (boundaryFourier (indexRevFun w) (-pointReverse t)) := by
  rw [boundaryFourierInv_eq_boundaryFourier]
  simp only [indexRevFun, Pi.smul_apply, map_smul]

/-- `F⁻¹ψ` is continuous for a test function `ψ`. -/
theorem continuous_boundaryFourierInv {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (hs : HasCompactSupport u) : Continuous (boundaryFourierInv u) := by
  have hc : Continuous (boundaryFourier (indexRevFun u)) :=
    continuous_boundaryFourier_of_hasCompactSupport
      ((indexRevCoord n).continuous.comp (hu.comp continuous_pointReverse))
      (hasCompactSupport_indexRevFun hs)
  have h : boundaryFourierInv u = fun t => ((2 * Real.pi) ^ n)⁻¹ •
      indexRevCoord n (boundaryFourier (indexRevFun u) (-pointReverse t)) :=
    funext (boundaryFourierInv_apply_eq u)
  rw [h]
  exact (continuous_const (y := ((2 * Real.pi) ^ n)⁻¹)).smul
    ((indexRevCoord n).continuous.comp (hc.comp continuous_pointReverse.neg))

/-- **The inverse transform of a test function decreases rapidly** [BDS82, 30.4, p. 247; 30.8,
p. 248]: for `ψ` smooth with compact support and every multi-index, given as a list of coordinates,
`|t^β F⁻¹ψ(t)|` is bounded. -/
theorem exists_prod_abs_mul_norm_boundaryFourierInv_le (L : List (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) :
    ∃ C, ∀ t, (L.map fun j => |t j|).prod * ‖boundaryFourierInv u t‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_boundaryFourier_le (L.map Fin.rev)
    (contDiff_indexRevFun hu) (hasCompactSupport_indexRevFun hs)
  set c := ((2 * Real.pi) ^ n)⁻¹
  set K := ‖(indexRevCoord n).toContinuousLinearMap‖
  refine ⟨|c| * K * C, fun t => ?_⟩
  set y := -pointReverse t
  have hprod : (L.map fun j => |t j|).prod = ((L.map Fin.rev).map fun j => |y j|).prod := by
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp [y, pointReverse]
  have hnorm : ‖boundaryFourierInv u t‖ ≤ |c| * K * ‖boundaryFourier (indexRevFun u) y‖ := by
    rw [boundaryFourierInv_apply_eq, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((indexRevCoord n).toContinuousLinearMap.le_opNorm _) (abs_nonneg _)
  have hP : 0 ≤ (L.map fun j => |t j|).prod :=
    List.prod_nonneg fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact abs_nonneg _
  calc (L.map fun j => |t j|).prod * ‖boundaryFourierInv u t‖
      ≤ (L.map fun j => |t j|).prod * (|c| * K * ‖boundaryFourier (indexRevFun u) y‖) :=
        mul_le_mul_of_nonneg_left hnorm hP
    _ = |c| * K * (((L.map Fin.rev).map fun j => |y j|).prod *
          ‖boundaryFourier (indexRevFun u) y‖) := by rw [hprod]; ring
    _ ≤ |c| * K * C := mul_le_mul_of_nonneg_left (hC y) (by positivity)

end CliffordAnalysis
