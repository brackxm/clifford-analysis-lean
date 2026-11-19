/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierSchwartz

/-!
# The hypercomplex Fourier transform is a bijection of the rapidly decreasing functions

[BDS82, 30.2–30.3, p. 246; 30.4, p. 247]. On the class `S_(r)(ℝⁿ; A)` of rapidly decreasing
functions [BDS82, 5.1, p. 32] (`IsRapidlyDecreasing`: `w` smooth with `|x^β ∂^α w(x)|` bounded for
all multi-indices) the hypercomplex Fourier transform
`Fw(x) = ∫ exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) w(t) dt` (`boundaryFourier`) and its inverse
`F⁻¹w(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) w(x) dx` (`boundaryFourierInv`) map the class into
itself (`IsRapidlyDecreasing.boundaryFourier`, `IsRapidlyDecreasing.boundaryFourierInv`), so with
the inversions of `Transform/FourierSchwartz.lean` `F` is a bijection of `S_(r)(ℝⁿ; A)` onto
itself with inverse `F⁻¹` (`bijOn_boundaryFourier_isRapidlyDecreasing`,
`rapidlyDecreasingFourierEquiv`) — the algebraic half of "`F` is a topological automorphism of
`S_(r)(ℝⁿ; A)`" in 30.4.

Not covered here: the continuity of `F` and `F⁻¹` for the seminorms of 5.2 ("topological"),
`Transform/FourierSchwartzContinuity.lean`; nor the one-variable transforms `F_j` of 30.3.

## The argument

The decay with all derivatives of `Fφ` for test functions (`Transform/FourierDecay.lean`),
carried over to the class. The class is closed under sums (`IsRapidlyDecreasing.add`) and under
multiplication by a coordinate (`IsRapidlyDecreasing.coord_smul`): by induction on `α`,
`∂^α(tᵢw) = tᵢ ∂^α w + v` with `v` again in the class (`exists_coordPartialWord_coord_smul_eq`), no
commutation of partial derivatives being needed. By 30.7 (iv), p. 248, every derivative of `Fw` is
`∂^α Fw = c F(v)(S x)` for a Clifford number `c`, a product `S` of the reflections `Sⱼ` and `v` in
the class (`exists_coordPartialWord_boundaryFourier_eq_of_isRapidlyDecreasing`), and `|x^β F(v)|` is
bounded by 30.7 (i), p. 247 (`exists_prod_abs_mul_norm_boundaryFourier_le_of_isRapidlyDecreasing`).
`F⁻¹` is `F` up to the reversal of the coordinates and a reflection
(`boundaryFourierInv_apply_eq`), both of which keep the class
(`IsRapidlyDecreasing.indexRevFun`, `IsRapidlyDecreasing.clm_comp_coordReflect`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)

theorem prod_abs_nonneg (L : List (Fin n)) (x : EuclideanPoint n) :
    0 ≤ (L.map fun j => |x j|).prod :=
  List.prod_nonneg fun a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact abs_nonneg _

/-! ## Closure properties of the class -/

theorem coordPartialWord_zero : ∀ A : List (Fin n),
    coordPartialWord A (0 : EuclideanPoint n → EuclideanCliffordCoordinates n) = 0
  | [] => rfl
  | i :: A => by
    funext x
    show lineDeriv ℝ (coordPartialWord A 0) x (standardBasisVector i) = 0
    rw [coordPartialWord_zero A]
    exact ((hasFDerivAt_const (0 : EuclideanCliffordCoordinates n) x).hasLineDerivAt
      (standardBasisVector i)).lineDeriv

@[deprecated (since := "2026-11-18")] alias iterLineDeriv_zero := coordPartialWord_zero

theorem isRapidlyDecreasing_zero :
    IsRapidlyDecreasing (0 : EuclideanPoint n → EuclideanCliffordCoordinates n) :=
  ⟨contDiff_const, fun A L => ⟨0, fun x => by simp [coordPartialWord_zero]⟩⟩

theorem coordPartialWord_add {f g : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ∀ A : List (Fin n),
    coordPartialWord A (f + g) = coordPartialWord A f + coordPartialWord A g
  | [] => rfl
  | i :: A => by
    funext x
    have hF := (contDiff_coordPartialWord hf A).differentiable (by simp) x
    have hG := (contDiff_coordPartialWord hg A).differentiable (by simp) x
    show lineDeriv ℝ (coordPartialWord A (f + g)) x (standardBasisVector i) =
      lineDeriv ℝ (coordPartialWord A f) x (standardBasisVector i) +
        lineDeriv ℝ (coordPartialWord A g) x (standardBasisVector i)
    rw [coordPartialWord_add hf hg A, (hF.add hG).lineDeriv_eq_fderiv, hF.lineDeriv_eq_fderiv,
      hG.lineDeriv_eq_fderiv, fderiv_add hF hG]
    rfl

@[deprecated (since := "2026-11-18")] alias iterLineDeriv_add := coordPartialWord_add

theorem IsRapidlyDecreasing.add {f g : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hf : IsRapidlyDecreasing f) (hg : IsRapidlyDecreasing g) : IsRapidlyDecreasing (f + g) := by
  refine ⟨hf.1.add hg.1, fun A L => ?_⟩
  obtain ⟨C₁, h₁⟩ := hf.2 A L
  obtain ⟨C₂, h₂⟩ := hg.2 A L
  refine ⟨C₁ + C₂, fun x => ?_⟩
  rw [coordPartialWord_add hf.1 hg.1, Pi.add_apply]
  have hP := prod_abs_nonneg L x
  set a := CliffordAnalysis.coordPartialWord A f x
  set b := CliffordAnalysis.coordPartialWord A g x
  calc (L.map fun j => |x j|).prod * ‖a + b‖
      ≤ (L.map fun j => |x j|).prod * (‖a‖ + ‖b‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hP
    _ = (L.map fun j => |x j|).prod * ‖a‖ + (L.map fun j => |x j|).prod * ‖b‖ := mul_add _ _ _
    _ ≤ C₁ + C₂ := add_le_add (h₁ x) (h₂ x)

/-- `∂ⱼ(tᵢ g + v) = δᵢⱼ g + tᵢ ∂ⱼ g + ∂ⱼ v` for `g` and `v` differentiable. -/
theorem lineDeriv_coord_smul_add {g v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hg : Differentiable ℝ g) (hv : Differentiable ℝ v) (i j : Fin n) (x : EuclideanPoint n) :
    lineDeriv ℝ (fun t => t i • g t + v t) x (standardBasisVector j) =
      (if i = j then g x else 0) + x i • lineDeriv ℝ g x (standardBasisVector j) +
        lineDeriv ℝ v x (standardBasisVector j) := by
  have hc : HasFDerivAt (fun t : EuclideanPoint n => t i)
      (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ) x := hasFDerivAt_apply i x
  have h : HasFDerivAt (fun t => t i • g t + v t) _ x :=
    (hc.smul (hg x).hasFDerivAt).add (hv x).hasFDerivAt
  rw [(h.hasLineDerivAt (standardBasisVector j)).lineDeriv, (hg x).lineDeriv_eq_fderiv,
    (hv x).lineDeriv_eq_fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, standardBasisVector,
    Pi.single_apply]
  split_ifs <;> simp [add_comm]

/-- **Leibniz for a coordinate**: `∂^α(tᵢw) = tᵢ ∂^α w + v` with `v` rapidly decreasing, for `w`
rapidly decreasing; `v` collects the terms where a derivative falls on `tᵢ`. -/
theorem exists_coordPartialWord_coord_smul_eq (i : Fin n) : ∀ (A : List (Fin n))
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n}, IsRapidlyDecreasing w →
    ∃ v, IsRapidlyDecreasing v ∧
      coordPartialWord A (fun t => t i • w t) = fun t => t i • coordPartialWord A w t + v t
  | [], w, _ => ⟨0, isRapidlyDecreasing_zero, by funext t; simp [coordPartialWord]⟩
  | j :: A, w, hw => by
    obtain ⟨v, hv, hA⟩ := exists_coordPartialWord_coord_smul_eq i A hw
    have hg := (hw.coordPartialWord A).1.differentiable (by simp)
    have hvd := hv.1.differentiable (by simp)
    have hv' := hv.coordPartialWord [j]
    have key : ∀ x, coordPartialWord (j :: A) (fun t => t i • w t) x =
        x i • coordPartialWord (j :: A) w x +
          ((if i = j then coordPartialWord A w x else 0) + coordPartialWord [j] v x) := fun x => by
      show lineDeriv ℝ (coordPartialWord A (fun t => t i • w t)) x (standardBasisVector j) = _
      rw [hA, lineDeriv_coord_smul_add hg hvd]
      show _ = x i • lineDeriv ℝ (coordPartialWord A w) x (standardBasisVector j) + _
      abel
    by_cases hji : i = j
    · refine ⟨coordPartialWord A w + coordPartialWord [j] v, (hw.coordPartialWord A).add hv', ?_⟩
      funext x
      rw [key x]
      simp [hji]
    · refine ⟨coordPartialWord [j] v, hv', ?_⟩
      funext x
      rw [key x]
      simp [hji]

@[deprecated (since := "2026-11-18")]
alias exists_iterLineDeriv_coord_smul_eq := exists_coordPartialWord_coord_smul_eq

/-- **`tᵢ w` is rapidly decreasing with `w`.** -/
theorem IsRapidlyDecreasing.coord_smul {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : IsRapidlyDecreasing w) (i : Fin n) : IsRapidlyDecreasing fun t => t i • w t := by
  refine ⟨(contDiff_apply ℝ (fun _ => ℝ) i).smul hw.1, fun A L => ?_⟩
  obtain ⟨v, hv, hA⟩ := exists_coordPartialWord_coord_smul_eq i A hw
  obtain ⟨C₁, h₁⟩ := hw.2 A (i :: L)
  obtain ⟨C₂, h₂⟩ := hv.2 [] L
  refine ⟨C₁ + C₂, fun x => ?_⟩
  rw [hA]
  have hP := prod_abs_nonneg L x
  have h₁x := h₁ x
  rw [List.map_cons, List.prod_cons] at h₁x
  calc (L.map fun j => |x j|).prod * ‖x i • CliffordAnalysis.coordPartialWord A w x + v x‖
      ≤ (L.map fun j => |x j|).prod * (|x i| * ‖CliffordAnalysis.coordPartialWord A w x‖ + ‖v x‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hP
        rw [norm_smul, Real.norm_eq_abs]
    _ = |x i| * (L.map fun j => |x j|).prod * ‖CliffordAnalysis.coordPartialWord A w x‖ +
          (L.map fun j => |x j|).prod * ‖v x‖ := by ring
    _ ≤ C₁ + C₂ := add_le_add h₁x (h₂ x)

/-- Composing with a continuous linear map `T` and a reflection `S_s` changes `∂^α` only by a
sign: `∂^α (T g ∘ S_s) = ε T(∂^α g ∘ S_s)`, `|ε| = 1`. -/
theorem exists_coordPartialWord_clm_comp_coordReflect_eq
    {g : EuclideanPoint n → EuclideanCliffordCoordinates n} (hg : ContDiff ℝ ∞ g)
    (T : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (s : Finset (Fin n)) : ∀ A : List (Fin n), ∃ ε : ℝ, |ε| = 1 ∧
      coordPartialWord A (fun x => T (g (coordReflect s x))) =
        fun x => ε • T (coordPartialWord A g (coordReflect s x))
  | [] => ⟨1, abs_one, by funext x; simp [coordPartialWord]⟩
  | j :: A => by
    obtain ⟨ε, hε, hA⟩ := exists_coordPartialWord_clm_comp_coordReflect_eq hg T s A
    by_cases hj : j ∈ s
    · refine ⟨-ε, by rw [abs_neg, hε], funext fun x => ?_⟩
      have hd := hasLineDerivAt_coordPartialWord hg j A (coordReflect s x)
      have h3 : HasLineDerivAt ℝ (fun y => ε • T (coordPartialWord A g (coordReflect s y)))
          ((ε • T) (-coordPartialWord (j :: A) g (coordReflect s x))) x (standardBasisVector j) :=
        HasLineDerivAt.clm_apply_left (ε • T) (HasLineDerivAt.comp_coordReflect_of_mem hj hd)
      show lineDeriv ℝ (coordPartialWord A (fun x => T (g (coordReflect s x)))) x
        (standardBasisVector j) = _
      rw [hA, h3.lineDeriv, smul_apply, map_neg, smul_neg, neg_smul]
    · refine ⟨ε, hε, funext fun x => ?_⟩
      have hd := hasLineDerivAt_coordPartialWord hg j A (coordReflect s x)
      have h3 : HasLineDerivAt ℝ (fun y => ε • T (coordPartialWord A g (coordReflect s y)))
          ((ε • T) (coordPartialWord (j :: A) g (coordReflect s x))) x (standardBasisVector j) :=
        HasLineDerivAt.clm_apply_left (ε • T) (HasLineDerivAt.comp_coordReflect hj hd)
      show lineDeriv ℝ (coordPartialWord A (fun x => T (g (coordReflect s x)))) x
        (standardBasisVector j) = _
      rw [hA, h3.lineDeriv, smul_apply]

@[deprecated (since := "2026-11-18")]
alias exists_iterLineDeriv_clm_comp_coordReflect_eq :=
  exists_coordPartialWord_clm_comp_coordReflect_eq

/-- `x ↦ T g(S_s x)` is rapidly decreasing with `g`, for `T` continuous linear and `S_s` a
product of the reflections `Sⱼ` of [BDS82, 30.7, p. 247]. -/
theorem IsRapidlyDecreasing.clm_comp_coordReflect
    {g : EuclideanPoint n → EuclideanCliffordCoordinates n} (hg : IsRapidlyDecreasing g)
    (T : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (s : Finset (Fin n)) : IsRapidlyDecreasing fun x => T (g (coordReflect s x)) := by
  refine ⟨T.contDiff.comp (hg.1.comp (contDiff_coordReflect s)), fun A L => ?_⟩
  obtain ⟨ε, hε, hA⟩ := exists_coordPartialWord_clm_comp_coordReflect_eq hg.1 T s A
  obtain ⟨C, hC⟩ := hg.2 A L
  refine ⟨‖T‖ * C, fun x => ?_⟩
  rw [hA]
  set y := coordReflect s x
  have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
    congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
  rw [hprod, norm_smul, Real.norm_eq_abs, hε, one_mul]
  calc (L.map fun j => |y j|).prod * ‖T (CliffordAnalysis.coordPartialWord A g y)‖
      ≤ (L.map fun j => |y j|).prod * (‖T‖ * ‖CliffordAnalysis.coordPartialWord A g y‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (prod_abs_nonneg L y)
    _ = ‖T‖ * ((L.map fun j => |y j|).prod * ‖CliffordAnalysis.coordPartialWord A g y‖) := by ring
    _ ≤ ‖T‖ * C := mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

/-! ## `F` and `F⁻¹` keep the class -/

/-- **The iterated derivatives of `Fw`** for `w` rapidly decreasing are `c F(v)(S_s x)` for a
Clifford number `c`, a reflection `S_s` and `v` rapidly decreasing [BDS82, 30.7 (iv), p. 248]. -/
theorem exists_coordPartialWord_boundaryFourier_eq_of_isRapidlyDecreasing (A : List (Fin n)) :
    ∀ {u : EuclideanPoint n → EuclideanCliffordCoordinates n}, IsRapidlyDecreasing u →
      ∃ (c : EuclideanCliffordCoordinates n) (s : Finset (Fin n))
        (v : EuclideanPoint n → EuclideanCliffordCoordinates n), IsRapidlyDecreasing v ∧
          ∀ x, coordPartialWord A (boundaryFourier u) x =
            𝕄 c (boundaryFourier v (coordReflect s x)) := by
  induction A with
  | nil =>
    intro u hu
    refine ⟨𝔈 1, ∅, u, hu, fun x => ?_⟩
    simp only [coordPartialWord, List.foldr_nil, coordReflect_empty, cliffordMulCoord_apply_coords,
      LinearEquiv.symm_apply_apply, one_mul, LinearEquiv.apply_symm_apply]
  | cons i A ih =>
    intro u hu
    obtain ⟨c, s, v, hv, hA⟩ := ih hu
    have hw := hv.coord_smul i
    have hvi : Integrable v volume := hv.integrable
    have hwi : Integrable (fun t : EuclideanPoint n => t i • v t) volume := hw.integrable
    set r := Finset.univ.filter (· < i)
    have hfun : coordPartialWord A (boundaryFourier u) =
        fun y => 𝕄 c (boundaryFourier v (coordReflect s y)) := funext hA
    by_cases his : i ∈ s
    · refine ⟨-𝕄 c (𝔈 (𝔢 i)), symmDiff r s, fun t => t i • v t, hw, fun x => ?_⟩
      have hd := hasLineDerivAt_boundaryFourier i hvi hwi (coordReflect s x)
      have h3 := HasLineDerivAt.clm_apply_left (𝕄 c)
        (HasLineDerivAt.comp_coordReflect_of_mem his hd)
      show lineDeriv ℝ (coordPartialWord A (boundaryFourier u)) x (standardBasisVector i) = _
      rw [hfun, h3.lineDeriv, map_neg, ← cliffordMulCoord_assoc, coordReflect_coordReflect]
      simp only [map_neg, neg_apply]
      rfl
    · refine ⟨𝕄 c (𝔈 (𝔢 i)), symmDiff r s, fun t => t i • v t, hw, fun x => ?_⟩
      have hd := hasLineDerivAt_boundaryFourier i hvi hwi (coordReflect s x)
      have h3 := HasLineDerivAt.clm_apply_left (𝕄 c) (HasLineDerivAt.comp_coordReflect his hd)
      show lineDeriv ℝ (coordPartialWord A (boundaryFourier u)) x (standardBasisVector i) = _
      rw [hfun, h3.lineDeriv, ← cliffordMulCoord_assoc, coordReflect_coordReflect]

@[deprecated (since := "2026-11-18")]
alias exists_iterLineDeriv_boundaryFourier_eq_of_isRapidlyDecreasing :=
  exists_coordPartialWord_boundaryFourier_eq_of_isRapidlyDecreasing

/-- **`F` maps `S_(r)(ℝⁿ; A)` into itself** [BDS82, 30.4, p. 247]: for `w` rapidly decreasing,
`Fw` is smooth and `|x^β ∂^α Fw(x)|` is bounded for all multi-indices. -/
theorem IsRapidlyDecreasing.boundaryFourier
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    IsRapidlyDecreasing (boundaryFourier w) := by
  refine ⟨contDiff_boundaryFourier_infty hw.hasIntegrableMoments, fun A L => ?_⟩
  obtain ⟨c, s, v, hv, hA⟩ := exists_coordPartialWord_boundaryFourier_eq_of_isRapidlyDecreasing A hw
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_boundaryFourier_le_of_isRapidlyDecreasing L hv
  refine ⟨‖𝕄 c‖ * C, fun x => ?_⟩
  set y := coordReflect s x
  have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
    congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
  rw [hA, hprod]
  calc (L.map fun j => |y j|).prod * ‖𝕄 c (CliffordAnalysis.boundaryFourier v y)‖
      ≤ (L.map fun j => |y j|).prod * (‖𝕄 c‖ * ‖CliffordAnalysis.boundaryFourier v y‖) :=
        mul_le_mul_of_nonneg_left ((𝕄 c).le_opNorm _) (prod_abs_nonneg L y)
    _ = ‖𝕄 c‖ * ((L.map fun j => |y j|).prod * ‖CliffordAnalysis.boundaryFourier v y‖) := by
        ring
    _ ≤ ‖𝕄 c‖ * C := mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

theorem coordReflect_univ (x : EuclideanPoint n) : coordReflect Finset.univ x = -x := by
  funext j; simp [coordReflect]

/-- **`F⁻¹` maps `S_(r)(ℝⁿ; A)` into itself** [BDS82, 30.3, p. 246; 30.4, p. 247]. -/
theorem IsRapidlyDecreasing.boundaryFourierInv
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    IsRapidlyDecreasing (boundaryFourierInv w) := by
  have h := hw.indexRevFun.boundaryFourier.indexRevFun.clm_comp_coordReflect
    (((2 * Real.pi) ^ n)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanCliffordCoordinates n))
    Finset.univ
  convert h using 1
  funext t
  rw [boundaryFourierInv_apply_eq, coordReflect_univ, smul_apply,
    ContinuousLinearMap.id_apply]
  simp only [CliffordAnalysis.indexRevFun, pointReverse_neg]

/-- **`F` is a bijection of `S_(r)(ℝⁿ; A)` onto itself with inverse `F⁻¹`** [BDS82, 30.4,
p. 247], the algebraic content of "`F` is a topological automorphism of `S_(r)(ℝⁿ; A)`". -/
theorem bijOn_boundaryFourier_isRapidlyDecreasing :
    BijOn (boundaryFourier (n := n)) {w | IsRapidlyDecreasing w} {w | IsRapidlyDecreasing w} :=
  InvOn.bijOn (f' := boundaryFourierInv)
    ⟨fun _ hw => IsRapidlyDecreasing.boundaryFourierInv_boundaryFourier hw,
      fun _ hw => IsRapidlyDecreasing.boundaryFourier_boundaryFourierInv hw⟩
    (fun _ hw => IsRapidlyDecreasing.boundaryFourier hw)
    (fun _ hw => IsRapidlyDecreasing.boundaryFourierInv hw)

/-- **The hypercomplex Fourier transform as a bijection of `S_(r)(ℝⁿ; A)`** [BDS82, 30.4, p. 247],
`w ↦ Fw` with inverse `w ↦ F⁻¹w`. -/
def rapidlyDecreasingFourierEquiv (n : ℕ) :
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n // IsRapidlyDecreasing w} ≃
      {w : EuclideanPoint n → EuclideanCliffordCoordinates n // IsRapidlyDecreasing w} where
  toFun w := ⟨boundaryFourier w.1, w.2.boundaryFourier⟩
  invFun w := ⟨boundaryFourierInv w.1, w.2.boundaryFourierInv⟩
  left_inv w := Subtype.ext w.2.boundaryFourierInv_boundaryFourier
  right_inv w := Subtype.ext w.2.boundaryFourier_boundaryFourierInv

end CliffordAnalysis
