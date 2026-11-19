/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierCalculus

/-!
# Rapid decay of the hypercomplex Fourier transform

[BDS82, 30.8, p. 248; 30.9, pp. 248–249, on `x₀ = 0`]. For `φ` smooth with compact support the
hypercomplex Fourier transform `Fφ(x) = ∫ exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) φ(t) dt` on `ℝⁿ` decreases
rapidly with all its derivatives: `|x^β Fφ(x)|` is bounded for every multi-index `β`
(`exists_prod_abs_mul_norm_boundaryFourier_le`), and so is `|x^β ∂^α Fφ(x)|`
(`exists_prod_abs_mul_norm_coordPartialWord_boundaryFourier_le`, first order
`exists_prod_abs_mul_norm_lineDeriv_boundaryFourier_le`) — the source's `Fφ ∈ S(ℝᵐ; A)`, each
`∂^α Fφ` being `c F(ψ) ∘ S_s` for a Clifford number `c`, a reflection `S_s` and a test function `ψ`
(`exists_coordPartialWord_boundaryFourier_eq`). From the calculation rules of
`Transform/FourierCalculus.lean`:
`F(∂ᵢφ)(x) = −xᵢ eᵢ S₁ ⋯ Sᵢ₋₁ Fφ(x)` gives `|xᵢ| |Fφ| ≤ C |F(∂ᵢφ) ∘ S|`
(`abs_mul_norm_boundaryFourier_le`), the reflections keeping `|x^β|`, and `|Fφ| ≤ C ∫ |φ|`
(`norm_boundaryFourier_le`); `∂_{xᵢ} Fφ = eᵢ S₁ ⋯ Sᵢ₋₁ F(tᵢ φ)`.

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

/-- `|Fφ(x)| ≤ C ∫ |φ|`. -/
theorem norm_boundaryFourier_le {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Integrable u) (x : EuclideanPoint n) :
    ‖boundaryFourier u x‖ ≤
      ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n) * ∫ t, ‖u t‖ := by
  set B := ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
    (hu.norm.const_mul _) (Eventually.of_forall fun t => ?_)
  refine ((𝕄).le_opNorm₂ _ _).trans ?_
  have hM := norm_nonneg (𝕄)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_cliffordExpBoundary_le t x) hM) (norm_nonneg _)

/-- `‖a‖ ≤ ‖eᵢ‖ ‖eᵢ a‖` in coordinates, as `eᵢ² = −1`. -/
theorem norm_le_norm_mul_norm_cliffordCoordMul_ι (i : Fin n) (a : EuclideanCliffordCoordinates n) :
    ‖a‖ ≤ ‖𝕄 (𝔈 (𝔢 i))‖ * ‖𝕄 (𝔈 (𝔢 i)) a‖ := by
  have h := cliffordCoordMul_ι_ι i a
  calc ‖a‖ = ‖𝕄 (𝔈 (𝔢 i)) (𝕄 (𝔈 (𝔢 i)) a)‖ := by rw [h, norm_neg]
    _ ≤ ‖𝕄 (𝔈 (𝔢 i))‖ * ‖𝕄 (𝔈 (𝔢 i)) a‖ := (𝕄 (𝔈 (𝔢 i))).le_opNorm _

theorem abs_coordReflect_apply (s : Finset (Fin n)) (x : EuclideanPoint n) (j : Fin n) :
    |coordReflect s x j| = |x j| := by
  simp only [coordReflect]; split_ifs <;> simp

/-- **`|xᵢ| |Fφ(x)| ≤ C |F(∂ᵢφ)(S₁ ⋯ Sᵢ₋₁ x)|`**, from [BDS82, 30.7 (i)]. -/
theorem abs_mul_norm_boundaryFourier_le (i : Fin n)
    {u u' : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hu' : Integrable u') (hd : ∀ t, HasLineDerivAt ℝ u (u' t) t (standardBasisVector i))
    (x : EuclideanPoint n) :
    |x i| * ‖boundaryFourier u x‖ ≤ ‖𝕄 (𝔈 (𝔢 i))‖ *
      ‖boundaryFourier u' (coordReflect (Finset.univ.filter (· < i)) x)‖ := by
  have h := boundaryFourier_lineDeriv i hu hu' hd (coordReflect (Finset.univ.filter (· < i)) x)
  rw [coordReflect_involutive, coordReflect_apply_of_not_mem (by simp)] at h
  rw [h, norm_neg, norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_mul_norm_cliffordCoordMul_ι i _) (abs_nonneg _)

/-- **The hypercomplex Fourier transform of a test function decreases rapidly** [BDS82, 30.8,
p. 247; 30.9 on `x₀ = 0`]: for `φ` smooth with compact support and every multi-index, given as a
list of coordinates, `|x^β Fφ(x)|` is bounded. -/
theorem exists_prod_abs_mul_norm_boundaryFourier_le (L : List (Fin n)) :
    ∀ {u : EuclideanPoint n → EuclideanCliffordCoordinates n}, ContDiff ℝ ∞ u →
      HasCompactSupport u → ∃ C, ∀ x, (L.map fun j => |x j|).prod * ‖boundaryFourier u x‖ ≤ C := by
  induction L with
  | nil =>
    intro u hu hs
    exact ⟨_, fun x => by
      simpa using norm_boundaryFourier_le (hu.continuous.integrable_of_hasCompactSupport hs) x⟩
  | cons i L ih =>
    intro u hu hs
    set u' := fun t => fderiv ℝ u t (standardBasisVector i)
    have hu' : ContDiff ℝ ∞ u' := (hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hs' : HasCompactSupport u' := hs.fderiv_apply (𝕜 := ℝ) _
    obtain ⟨C, hC⟩ := ih hu' hs'
    refine ⟨‖𝕄 (𝔈 (𝔢 i))‖ * C, fun x => ?_⟩
    have hd : ∀ t, HasLineDerivAt ℝ u (u' t) t (standardBasisVector i) := fun t =>
      ((hu.differentiable (by simp)) t).hasFDerivAt.hasLineDerivAt _
    have h1 := abs_mul_norm_boundaryFourier_le i
      (hu.continuous.integrable_of_hasCompactSupport hs)
      (hu'.continuous.integrable_of_hasCompactSupport hs') hd x
    set y := coordReflect (Finset.univ.filter (· < i)) x
    have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
      congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
    have hP : 0 ≤ (L.map fun j => |x j|).prod :=
      List.prod_nonneg fun a ha => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
    rw [List.map_cons, List.prod_cons]
    calc |x i| * (L.map fun j => |x j|).prod * ‖boundaryFourier u x‖
        = (L.map fun j => |x j|).prod * (|x i| * ‖boundaryFourier u x‖) := by ring
      _ ≤ (L.map fun j => |x j|).prod * (‖𝕄 (𝔈 (𝔢 i))‖ * ‖boundaryFourier u' y‖) :=
          mul_le_mul_of_nonneg_left h1 hP
      _ = ‖𝕄 (𝔈 (𝔢 i))‖ * ((L.map fun j => |y j|).prod * ‖boundaryFourier u' y‖) := by
          rw [hprod]; ring
      _ ≤ ‖𝕄 (𝔈 (𝔢 i))‖ * C := mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

/-- **and so do its first derivatives** [BDS82, 30.8, p. 248]: `|x^β ∂_{xᵢ} Fφ(x)|` is bounded,
since `∂_{xᵢ} Fφ = eᵢ S₁ ⋯ Sᵢ₋₁ F(tᵢ φ)` [BDS82, 30.7 (iv)] with `tᵢ φ` again a test function. -/
theorem exists_prod_abs_mul_norm_lineDeriv_boundaryFourier_le (i : Fin n) (L : List (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) :
    ∃ C, ∀ x, (L.map fun j => |x j|).prod *
      ‖lineDeriv ℝ (boundaryFourier u) x (standardBasisVector i)‖ ≤ C := by
  set v : EuclideanPoint n → EuclideanCliffordCoordinates n := fun t => t i • u t with hvdef
  have hv : ContDiff ℝ ∞ v := by
    have h := (contDiff_apply ℝ (fun _ => ℝ) i).smul hu
    exact h
  have hvs : HasCompactSupport v := by
    have h := hs.smul_left (f := fun t : EuclideanPoint n => t i)
    exact h
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_boundaryFourier_le L hv hvs
  refine ⟨‖𝕄 (𝔈 (𝔢 i))‖ * C, fun x => ?_⟩
  set y := coordReflect (Finset.univ.filter (· < i)) x
  have hvi : Integrable (fun t : EuclideanPoint n => t i • u t) volume := by
    have h := hv.continuous.integrable_of_hasCompactSupport (μ := volume) hvs
    exact h
  have hd := (hasLineDerivAt_boundaryFourier i (hu.continuous.integrable_of_hasCompactSupport hs)
    hvi x).lineDeriv
  have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
    congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
  have hP : 0 ≤ (L.map fun j => |y j|).prod :=
    List.prod_nonneg fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
  rw [hd, hprod]
  calc (L.map fun j => |y j|).prod * ‖𝕄 (𝔈 (𝔢 i)) (boundaryFourier v y)‖
      ≤ (L.map fun j => |y j|).prod * (‖𝕄 (𝔈 (𝔢 i))‖ * ‖boundaryFourier v y‖) :=
        mul_le_mul_of_nonneg_left ((𝕄 (𝔈 (𝔢 i))).le_opNorm _) hP
    _ = ‖𝕄 (𝔈 (𝔢 i))‖ * ((L.map fun j => |y j|).prod * ‖boundaryFourier v y‖) := by ring
    _ ≤ ‖𝕄 (𝔈 (𝔢 i))‖ * C := mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

/-! ## Derivatives of every order -/

/-- The iterated derivative `∂_{a₁} ⋯ ∂_{aₖ} g` along the coordinate directions of a list. -/
def coordPartialWord (A : List (Fin n)) (g : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  A.foldr (fun i h => fun x => lineDeriv ℝ h x (standardBasisVector i)) g

@[deprecated (since := "2026-11-18")] alias iterLineDeriv := coordPartialWord

theorem coordReflect_coordReflect (s t : Finset (Fin n)) (x : EuclideanPoint n) :
    coordReflect s (coordReflect t x) = coordReflect (symmDiff s t) x := by
  funext j
  simp only [coordReflect, Finset.mem_symmDiff]
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht]

theorem coordReflect_empty (x : EuclideanPoint n) : coordReflect ∅ x = x := by
  funext j; simp [coordReflect]

/-- Along a reflected direction the line derivative changes sign. -/
theorem HasLineDerivAt.comp_coordReflect_of_mem
    {f : EuclideanPoint n → EuclideanCliffordCoordinates n} {f' : EuclideanCliffordCoordinates n}
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) {x : EuclideanPoint n}
    (h : HasLineDerivAt ℝ f f' (coordReflect s x) (standardBasisVector i)) :
    HasLineDerivAt ℝ (fun y => f (coordReflect s y)) (-f') x (standardBasisVector i) := by
  unfold HasLineDerivAt at h ⊢
  have hfun : (fun t : ℝ => f (coordReflect s (x + t • standardBasisVector i))) =
      fun t => f (coordReflect s x + (-t) • standardBasisVector i) := by
    funext t
    congr 1
    funext j
    simp only [coordReflect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, standardBasisVector,
      Pi.single_apply]
    by_cases hj : j ∈ s
    · by_cases hji : j = i
      · subst hji; simp [hj]; ring
      · simp [hj, hji]
    · have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [hj, hji]
  rw [hfun]
  have h2 := HasDerivAt.scomp_of_eq (0 : ℝ) h ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
  convert h2 using 1
  · funext t; simp [neg_smul]
  · simp

/-- A continuous linear map carries line derivatives. -/
theorem HasLineDerivAt.clm_apply_left {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {f' : F} {x v : E} (h : HasLineDerivAt ℝ f f' x v) :
    HasLineDerivAt ℝ (fun y => L (f y)) (L f') x v := by
  unfold HasLineDerivAt at h ⊢
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

/-- **The iterated derivatives of `Fφ`** are `c F(ψ)(S_s x)` for a Clifford number `c`, a reflection
`S_s` and a test function `ψ` [BDS82, 30.7 (iv)], `φ` a test function. -/
theorem exists_coordPartialWord_boundaryFourier_eq (A : List (Fin n)) :
    ∀ {u : EuclideanPoint n → EuclideanCliffordCoordinates n}, ContDiff ℝ ∞ u →
      HasCompactSupport u → ∃ (c : EuclideanCliffordCoordinates n) (s : Finset (Fin n))
        (v : EuclideanPoint n → EuclideanCliffordCoordinates n), ContDiff ℝ ∞ v ∧
          HasCompactSupport v ∧
          ∀ x, coordPartialWord A (boundaryFourier u) x =
            𝕄 c (boundaryFourier v (coordReflect s x)) := by
  induction A with
  | nil =>
    intro u hu hs
    refine ⟨𝔈 1, ∅, u, hu, hs, fun x => ?_⟩
    simp only [coordPartialWord, List.foldr_nil, coordReflect_empty, cliffordMulCoord_apply_coords,
      LinearEquiv.symm_apply_apply, one_mul, LinearEquiv.apply_symm_apply]
  | cons i A ih =>
    intro u hu hs
    obtain ⟨c, s, v, hv, hvs, hA⟩ := ih hu hs
    set w : EuclideanPoint n → EuclideanCliffordCoordinates n := fun t => t i • v t
    have hw : ContDiff ℝ ∞ w := by
      have h := (contDiff_apply ℝ (fun _ => ℝ) i).smul hv
      exact h
    have hws : HasCompactSupport w := by
      have h := hvs.smul_left (f := fun t : EuclideanPoint n => t i)
      exact h
    have hvi : Integrable v volume := hv.continuous.integrable_of_hasCompactSupport hvs
    have hwi : Integrable (fun t : EuclideanPoint n => t i • v t) volume := by
      have h := hw.continuous.integrable_of_hasCompactSupport (μ := volume) hws
      exact h
    set r := Finset.univ.filter (· < i)
    by_cases his : i ∈ s
    · refine ⟨-𝕄 c (𝔈 (𝔢 i)), symmDiff r s, w, hw, hws, fun x => ?_⟩
      have hd := (hasLineDerivAt_boundaryFourier i hvi hwi (coordReflect s x))
      have h2 := HasLineDerivAt.comp_coordReflect_of_mem his hd
      have h3 := HasLineDerivAt.clm_apply_left (𝕄 c) h2
      have hfun : coordPartialWord A (boundaryFourier u) =
          fun y => 𝕄 c (boundaryFourier v (coordReflect s y)) := funext hA
      show lineDeriv ℝ (coordPartialWord A (boundaryFourier u)) x (standardBasisVector i) = _
      rw [hfun, h3.lineDeriv, map_neg, ← cliffordMulCoord_assoc, coordReflect_coordReflect]
      simp only [map_neg, neg_apply]
      rfl
    · refine ⟨𝕄 c (𝔈 (𝔢 i)), symmDiff r s, w, hw, hws, fun x => ?_⟩
      have hd := (hasLineDerivAt_boundaryFourier i hvi hwi (coordReflect s x))
      have h2 := HasLineDerivAt.comp_coordReflect his hd
      have h3 := HasLineDerivAt.clm_apply_left (𝕄 c) h2
      have hfun : coordPartialWord A (boundaryFourier u) =
          fun y => 𝕄 c (boundaryFourier v (coordReflect s y)) := funext hA
      show lineDeriv ℝ (coordPartialWord A (boundaryFourier u)) x (standardBasisVector i) = _
      rw [hfun, h3.lineDeriv, ← cliffordMulCoord_assoc, coordReflect_coordReflect]

@[deprecated (since := "2026-11-18")]
alias exists_iterLineDeriv_boundaryFourier_eq := exists_coordPartialWord_boundaryFourier_eq

/-- **`Fφ` restricted to `ℝⁿ` is rapidly decreasing with all its derivatives** [BDS82, 30.8,
p. 247]: for `φ` smooth with compact support, `|x^β ∂^α Fφ(x)|` is bounded for all
multi-indices, given as lists of coordinates. -/
theorem exists_prod_abs_mul_norm_coordPartialWord_boundaryFourier_le (A L : List (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) :
    ∃ C, ∀ x, (L.map fun j => |x j|).prod * ‖coordPartialWord A (boundaryFourier u) x‖ ≤ C := by
  obtain ⟨c, s, v, hv, hvs, hA⟩ := exists_coordPartialWord_boundaryFourier_eq A hu hs
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_boundaryFourier_le L hv hvs
  refine ⟨‖𝕄 c‖ * C, fun x => ?_⟩
  set y := coordReflect s x
  have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
    congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
  have hP : 0 ≤ (L.map fun j => |y j|).prod :=
    List.prod_nonneg fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
  rw [hA, hprod]
  calc (L.map fun j => |y j|).prod * ‖𝕄 c (boundaryFourier v y)‖
      ≤ (L.map fun j => |y j|).prod * (‖𝕄 c‖ * ‖boundaryFourier v y‖) :=
        mul_le_mul_of_nonneg_left ((𝕄 c).le_opNorm _) hP
    _ = ‖𝕄 c‖ * ((L.map fun j => |y j|).prod * ‖boundaryFourier v y‖) := by ring
    _ ≤ ‖𝕄 c‖ * C := mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

@[deprecated (since := "2026-11-18")]
alias exists_prod_abs_mul_norm_iterLineDeriv_boundaryFourier_le :=
  exists_prod_abs_mul_norm_coordPartialWord_boundaryFourier_le

end CliffordAnalysis
