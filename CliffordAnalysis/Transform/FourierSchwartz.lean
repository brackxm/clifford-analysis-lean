/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierRightInverse
public import CliffordAnalysis.Transform.FourierPaleyWiener
public import ClassicalAnalysis.Calculus.IteratedFDerivSymmetric

/-!
# Inversion of the hypercomplex Fourier transform on rapidly decreasing functions

[BDS82, 30.2, p. 246; 30.4, p. 247]. With `Fw(x) = ∫ exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) w(t) dt`
(`boundaryFourier`) and `F⁻¹w(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) w(x) dx`
(`boundaryFourierInv`), both halves of the inversion of 30.4 hold on `L¹`:

* `F⁻¹(Fw) = w` for `w` continuous and integrable with `Fw` integrable
  (`boundaryFourierInv_boundaryFourier_of_integrable`);
* `F(F⁻¹w) = w` for `w` continuous and integrable with `F⁻¹w` integrable
  (`boundaryFourier_boundaryFourierInv_of_integrable`).

On the source's class `S_(r)(ℝⁿ; A)` [BDS82, 5.1, p. 32] (`IsRapidlyDecreasing`: `w` smooth
with `|x^β ∂^α w(x)|` bounded for all multi-indices) `Fw` and `F⁻¹w` decrease rapidly
(`exists_prod_abs_mul_norm_boundaryFourier_le_of_isRapidlyDecreasing`) and are integrable, so
`F⁻¹F = FF⁻¹ = id` there (`IsRapidlyDecreasing.boundaryFourierInv_boundaryFourier`,
`IsRapidlyDecreasing.boundaryFourier_boundaryFourierInv`). `Fu` is smooth when all the moments
`t^β u` are integrable (`contDiff_boundaryFourier_infty`), with
`DFu(x) h = ∑ᵢ hᵢ eᵢ F(tᵢu)(S₁ ⋯ Sᵢ₋₁ x)` (`hasFDerivAt_boundaryFourier`, 30.7 (iv), p. 248); in
particular `F⁻¹w` is smooth for `w ∈ S_(r)(ℝⁿ; A)` (`IsRapidlyDecreasing.contDiff_boundaryFourierInv`).

Here only the decay of `Fw` and its smoothness are proved; `F(S_(r)) ⊆ S_(r)` with the derivatives
is `Transform/FourierSchwartzAutomorphism.lean`, the continuity
`Transform/FourierSchwartzContinuity.lean`.

## The argument

Not the source's componentwise appeal to the classical inversion (30.3), but duality. For a real
test function `g`, Fubini twice moves both transforms onto `g`:
`∫ g F⁻¹(Fw) = (2π)⁻ⁿ ∫ [∫ G(x) E(s, x) dx] w(s) ds` with `G(x) = ∫ g(t) Ē(t, x) dt`
(`integral_smul_boundaryFourierInv_eq`, `integral_cliffordCoordMul_boundaryFourier_eq`). Clifford
conjugation reverses products and sends `exp(a eⱼ)` to `exp(−a eⱼ)`, so it exchanges the kernel and
the inverse kernel (`cliffordConj_cliffordExpBoundary`): `G` is the conjugate of `F g`
(`integral_smul_invKernel_eq`) and the bracket is the conjugate of `(2π)ⁿ F⁻¹F g = (2π)ⁿ g`, the
inversion for test functions (`boundaryFourierInv_boundaryFourier`,
`integral_conj_boundaryFourier_mul_kernel`). Hence `∫ g F⁻¹(Fw) = ∫ g w` for every `g`
(`integral_smul_boundaryFourierInv_boundaryFourier`), and `F⁻¹(Fw) = w` by continuity
(`ae_eq_zero_of_integral_contDiff_smul_eq_zero`). The other order follows from the reversal
`w ↦ ρw(xₙ, …, x₁)` (`boundaryFourier_boundaryFourierInv_of`), which keeps `S_(r)(ℝⁿ; A)`
(`IsRapidlyDecreasing.indexRevFun`). The decay of `Fw` is that of
`Transform/FourierDecay.lean`, `|xᵢ| |Fw| ≤ C |F(∂ᵢw) ∘ S|` from 30.7 (i), p. 247
(`abs_mul_norm_boundaryFourier_le`), which needs only `w` and `∂ᵢw` integrable.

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
local notation "ℭ" => cliffordConjCoordinates n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)

/-! ## Clifford conjugation of the kernels -/

theorem cliffordConjCoordinates_cliffordCoordMul (a b : EuclideanCliffordCoordinates n) :
    ℭ (𝕄 a b) = 𝕄 (ℭ b) (ℭ a) := by
  obtain ⟨a, rfl⟩ := (𝔈).surjective a
  obtain ⟨b, rfl⟩ := (𝔈).surjective b
  rw [← euclideanCliffordCoordinateEquiv_mul, cliffordConjCoordinates_apply,
    cliffordConjCoordinates_apply, cliffordConjCoordinates_apply, cliffordConj_mul,
    euclideanCliffordCoordinateEquiv_mul]

theorem cliffordConjCoordinates_cliffordConjCoordinates (a : EuclideanCliffordCoordinates n) :
    ℭ (ℭ a) = a := by
  obtain ⟨a, rfl⟩ := (𝔈).surjective a
  rw [cliffordConjCoordinates_apply, cliffordConjCoordinates_apply, cliffordConj_cliffordConj]

theorem cliffordConjCoordinates_one : ℭ (𝔈 1) = 𝔈 1 := by
  rw [cliffordConjCoordinates_apply, cliffordConj_one]

theorem cliffordConj_list_prod (l : List (EuclideanCliffordAlgebra n)) :
    cliffordConj l.prod = (l.reverse.map cliffordConj).prod := by
  induction l with
  | nil => simp [cliffordConj_one]
  | cons a l ih =>
    rw [List.prod_cons, cliffordConj_mul, ih, List.reverse_cons, List.map_append,
      List.prod_append]
    simp

theorem cliffordConj_expFactor (a : ℝ) (j : Fin n) :
    cliffordConj (expFactor a j) = expFactor (-a) j := by
  simp only [expFactor, map_add, map_smul, cliffordConj_one, cliffordConj_ι, Real.cos_neg,
    Real.sin_neg, neg_smul, smul_neg]

/-- **The inverse kernel is the conjugate of the kernel**:
`(exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ))‾ = exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁)`. -/
theorem cliffordConj_cliffordExpBoundary (t x : EuclideanPoint n) :
    cliffordConj (cliffordExpBoundary t x) =
      cliffordExpProduct (-t) (List.finRange n).reverse x := by
  rw [cliffordExpBoundary, cliffordExpProduct, cliffordConj_list_prod, cliffordExpProduct,
    ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, cliffordExpFactor_eq_expFactor, cliffordConj_expFactor,
    Pi.neg_apply, neg_mul]

/-- The inverse kernel `exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁)` in coordinates. -/
theorem cliffordConjCoordinates_cliffordExpBoundary (t x : EuclideanPoint n) :
    ℭ (𝔈 (cliffordExpBoundary t x)) = 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x) := by
  rw [cliffordConjCoordinates_apply, cliffordConj_cliffordExpBoundary]

theorem cliffordConjCoordinates_invKernel (t x : EuclideanPoint n) :
    ℭ (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) = 𝔈 (cliffordExpBoundary t x) := by
  rw [← cliffordConjCoordinates_cliffordExpBoundary,
    cliffordConjCoordinates_cliffordConjCoordinates]

/-! ## Continuity -/

theorem continuous_cliffordExpProduct_neg_reverse :
    Continuous fun q : EuclideanPoint n × EuclideanPoint n =>
      𝔈 (cliffordExpProduct (-q.1) (List.finRange n).reverse q.2) := by
  have h := (contDiff_cliffordExpProduct (n := n) (List.finRange n).reverse).continuous
  have h2 : Continuous fun q : EuclideanPoint n × EuclideanPoint n =>
      ((-q.1, q.2) : EuclideanPoint n × EuclideanPoint n) :=
    continuous_fst.neg.prodMk continuous_snd
  have h3 := h.comp h2
  exact h3

theorem norm_cliffordExpProduct_neg_reverse_le (t x : EuclideanPoint n) :
    ‖𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)‖ ≤
      ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n := by
  have h := norm_cliffordExpProduct_le (-t) (List.finRange n).reverse x
  rwa [List.length_reverse, List.length_finRange] at h

/-- `Fu` is continuous for `u` integrable. -/
theorem continuous_boundaryFourier_of_integrable
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u) :
    Continuous (boundaryFourier u) := by
  refine continuous_of_dominated (bound := fun t =>
      ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n) * ‖u t‖)
    (fun x => (integrable_boundaryFourier_integrand hu x).1)
    (fun x => Eventually.of_forall fun t => ?_) (hu.norm.const_mul _)
    (Eventually.of_forall fun t => ?_)
  · refine ((𝕄).le_opNorm₂ _ _).trans ?_
    gcongr
    exact norm_cliffordExpBoundary_le t x
  · exact ((𝕄).continuous.comp (cliffordSmooth_cliffordExpBoundary t).continuous).clm_apply
      continuous_const

/-- `F⁻¹v` is continuous for `v` integrable. -/
theorem continuous_boundaryFourierInv_of_integrable
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : Integrable v) :
    Continuous (boundaryFourierInv v) := by
  have h : Continuous fun t : EuclideanPoint n =>
      ∫ x, 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x) := by
    refine continuous_of_dominated (bound := fun x =>
        ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n) * ‖v x‖)
      (fun t => ?_) (fun t => Eventually.of_forall fun x => ?_) (hv.norm.const_mul _)
      (Eventually.of_forall fun x => ?_)
    · exact ((𝕄).aestronglyMeasurable_comp₂ (continuous_cliffordExpProduct_neg_reverse.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable hv.1)
    · refine ((𝕄).le_opNorm₂ _ _).trans ?_
      gcongr
      exact norm_cliffordExpProduct_neg_reverse_le t x
    · exact ((𝕄).continuous.comp (continuous_cliffordExpProduct_neg_reverse.comp
        (continuous_id.prodMk continuous_const))).clm_apply continuous_const
  have h2 := (continuous_const (y := ((2 * Real.pi) ^ n)⁻¹)).smul h
  exact h2

/-- The transform of a test function is integrable. -/
theorem integrable_boundaryFourier_of_hasCompactSupport
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : Integrable (boundaryFourier u) := by
  have h := integrable_boundaryFourier_headMerge hu hs le_rfl (0 : EuclideanPoint n)
  have hm : ∀ x : Fin n → ℝ, headMerge n x (0 : EuclideanPoint n) = x := fun x => by
    funext j; simp [headMerge, j.isLt]
  simpa only [hm] using h

/-! ## Inversion by duality -/

/-- `𝕄 (𝔈 1) b = b`. -/
theorem cliffordCoordMul_one_left (b : EuclideanCliffordCoordinates n) : 𝕄 (𝔈 1) b = b := by
  simp only [cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, one_mul,
    LinearEquiv.apply_symm_apply]

/-- `𝕄 a (𝔈 1) = a`. -/
theorem cliffordCoordMul_one_right (a : EuclideanCliffordCoordinates n) : 𝕄 a (𝔈 1) = a := by
  simp only [cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, mul_one,
    LinearEquiv.apply_symm_apply]

/-- **Fubini for `F⁻¹`**:
`∫ g(t) F⁻¹v(t) dt = (2π)⁻ⁿ ∫ [∫ g(t) exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) dt] v(x) dx` for `v`
continuous and integrable and `g` continuous with compact support. -/
theorem integral_smul_boundaryFourierInv_eq
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hvc : Continuous v)
    (hv : Integrable v) {g : EuclideanPoint n → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) :
    ∫ t, g t • boundaryFourierInv v t = ((2 * Real.pi) ^ n)⁻¹ • ∫ x,
      𝕄 (∫ t, g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x) := by
  obtain ⟨B, hB⟩ : ∃ B, B = ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n := ⟨_, rfl⟩
  have hprod : Integrable (Function.uncurry fun t x =>
      𝕄 (g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x))
      (volume.prod volume) := by
    have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgs
    have hc : Continuous fun q : EuclideanPoint n × EuclideanPoint n =>
        𝕄 (g q.1 • 𝔈 (cliffordExpProduct (-q.1) (List.finRange n).reverse q.2)) (v q.2) :=
      ((𝕄).continuous.comp ((hg.comp continuous_fst).smul
        continuous_cliffordExpProduct_neg_reverse)).clm_apply (hvc.comp continuous_snd)
    refine Integrable.mono' ((hgi.norm.mul_prod hv.norm).const_mul (‖𝕄‖ * B))
      hc.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    rw [norm_smul]
    have h1 := norm_cliffordExpProduct_neg_reverse_le q.1 q.2
    rw [← hB] at h1
    calc ‖𝕄‖ * (‖g q.1‖ * ‖𝔈 (cliffordExpProduct (-q.1) (List.finRange n).reverse q.2)‖) *
          ‖v q.2‖
        ≤ ‖𝕄‖ * (‖g q.1‖ * B) * ‖v q.2‖ := by gcongr
      _ = ‖𝕄‖ * B * (‖g q.1‖ * ‖v q.2‖) := by ring
  have hswap := integral_integral_swap hprod
  have hGint : ∀ x, Integrable fun t =>
      g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x) := fun x =>
    (hg.smul (continuous_cliffordExpProduct_neg_reverse.comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport hgs.smul_right
  calc ∫ t, g t • boundaryFourierInv v t
      = ∫ t, ((2 * Real.pi) ^ n)⁻¹ • ∫ x,
          𝕄 (g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        show g t • (((2 * Real.pi) ^ n)⁻¹ •
          ∫ x, 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x)) = _
        rw [smul_comm (g t), ← integral_smul]
        refine congrArg (_ • ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
        show g t • 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x) =
          𝕄 (g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x)
        rw [map_smul, smul_apply]
    _ = ((2 * Real.pi) ^ n)⁻¹ • ∫ x, ∫ t,
          𝕄 (g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x) := by
        rw [integral_smul]
        exact congrArg (_ • ·) hswap
    _ = _ := by
        refine congrArg (_ • ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
        exact ((𝕄).flip (v x)).integral_comp_comm (hGint x)

/-- **Fubini for `F`**: `∫ G(x) Fw(x) dx = ∫ [∫ G(x) exp(s₁x₁e₁) ⋯ exp(sₙxₙeₙ) dx] w(s) ds` for
`G` and `w` continuous and integrable. -/
theorem integral_cliffordCoordMul_boundaryFourier_eq
    {G w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hGc : Continuous G)
    (hGi : Integrable G) (hw : Continuous w) (hwi : Integrable w) :
    ∫ x, 𝕄 (G x) (boundaryFourier w x) =
      ∫ s, 𝕄 (∫ x, 𝕄 (G x) (𝔈 (cliffordExpBoundary s x))) (w s) := by
  obtain ⟨B, hB⟩ : ∃ B, B = ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n := ⟨_, rfl⟩
  have hKe : Continuous fun q : EuclideanPoint n × EuclideanPoint n =>
      𝔈 (cliffordExpBoundary q.1 q.2) := by
    have h := (contDiff_cliffordExpBoundary (n := n)).continuous
    exact h
  have hsw : Continuous fun q : EuclideanPoint n × EuclideanPoint n =>
      ((q.2, q.1) : EuclideanPoint n × EuclideanPoint n) := continuous_snd.prodMk continuous_fst
  have hKe' := hKe.comp hsw
  have hprod : Integrable (Function.uncurry fun x s =>
      𝕄 (𝕄 (G x) (𝔈 (cliffordExpBoundary s x))) (w s)) (volume.prod volume) := by
    have hc1 : Continuous fun q : EuclideanPoint n × EuclideanPoint n =>
        𝕄 (G q.1) (𝔈 (cliffordExpBoundary q.2 q.1)) :=
      ((𝕄).continuous.comp (hGc.comp continuous_fst)).clm_apply hKe'
    have hc2 : Continuous fun q : EuclideanPoint n × EuclideanPoint n =>
        𝕄 (𝕄 (G q.1) (𝔈 (cliffordExpBoundary q.2 q.1))) (w q.2) :=
      ((𝕄).continuous.comp hc1).clm_apply (hw.comp continuous_snd)
    refine Integrable.mono' ((hGi.norm.mul_prod hwi.norm).const_mul (‖𝕄‖ * (‖𝕄‖ * B)))
      hc2.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    have h1 := (𝕄).le_opNorm₂ (G q.1) (𝔈 (cliffordExpBoundary q.2 q.1))
    have h2 := norm_cliffordExpBoundary_le q.2 q.1
    rw [← hB] at h2
    calc ‖𝕄‖ * ‖𝕄 (G q.1) (𝔈 (cliffordExpBoundary q.2 q.1))‖ * ‖w q.2‖
        ≤ ‖𝕄‖ * (‖𝕄‖ * ‖G q.1‖ * B) * ‖w q.2‖ := by
          gcongr
          exact h1.trans (by gcongr)
      _ = ‖𝕄‖ * (‖𝕄‖ * B) * (‖G q.1‖ * ‖w q.2‖) := by ring
  have hHint : ∀ s, Integrable fun x => 𝕄 (G x) (𝔈 (cliffordExpBoundary s x)) := fun s => by
    have hc : Continuous fun x => 𝕄 (G x) (𝔈 (cliffordExpBoundary s x)) :=
      ((𝕄).continuous.comp hGc).clm_apply (cliffordSmooth_cliffordExpBoundary s).continuous
    refine Integrable.mono' (hGi.norm.mul_const (‖𝕄‖ * B)) hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    have h2 := norm_cliffordExpBoundary_le s x
    rw [← hB] at h2
    calc ‖𝕄‖ * ‖G x‖ * ‖𝔈 (cliffordExpBoundary s x)‖ ≤ ‖𝕄‖ * ‖G x‖ * B := by gcongr
      _ = ‖G x‖ * (‖𝕄‖ * B) := by ring
  calc ∫ x, 𝕄 (G x) (boundaryFourier w x)
      = ∫ x, ∫ s, 𝕄 (𝕄 (G x) (𝔈 (cliffordExpBoundary s x))) (w s) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show 𝕄 (G x) (∫ s, 𝕄 (𝔈 (cliffordExpBoundary s x)) (w s)) = _
        rw [← (𝕄 (G x)).integral_comp_comm (integrable_boundaryFourier_integrand hwi x)]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        exact (cliffordMulCoord_assoc _ _ _).symm
    _ = ∫ s, ∫ x, 𝕄 (𝕄 (G x) (𝔈 (cliffordExpBoundary s x))) (w s) := integral_integral_swap hprod
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        exact ((𝕄).flip (w s)).integral_comp_comm (hHint s)

/-- **Conjugation exchanges the kernels**: `∫ g(t) exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) dt` is the
conjugate of `F g(x)`, for `g` real, continuous, with compact support. -/
theorem integral_smul_invKernel_eq {g : EuclideanPoint n → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) (x : EuclideanPoint n) :
    ∫ t, g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x) =
      ℭ (boundaryFourier (fun t => g t • 𝔈 1) x) := by
  have hint : Integrable fun t => g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x) :=
    (hg.smul (continuous_cliffordExpProduct_neg_reverse.comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport hgs.smul_right
  rw [← cliffordConjCoordinates_cliffordConjCoordinates
    (∫ t, g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))]
  refine congrArg ℭ ?_
  show (ℭ).toContinuousLinearMap _ = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show ℭ (g t • 𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) =
    𝕄 (𝔈 (cliffordExpBoundary t x)) (g t • 𝔈 1)
  rw [map_smul, cliffordConjCoordinates_invKernel, map_smul, cliffordCoordMul_one_right]

/-- **The transform of `F⁻¹F g = g`, conjugated**: for `g` a real test function,
`(2π)⁻ⁿ ∫ (F g(x))‾ exp(s₁x₁e₁) ⋯ exp(sₙxₙeₙ) dx = g(s)`. -/
theorem integral_conj_boundaryFourier_mul_kernel {g : EuclideanPoint n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (s : EuclideanPoint n) :
    ((2 * Real.pi) ^ n)⁻¹ • ∫ x, 𝕄 (ℭ (boundaryFourier (fun t => g t • 𝔈 1) x))
      (𝔈 (cliffordExpBoundary s x)) = g s • 𝔈 1 := by
  have hψ : ContDiff ℝ ∞ fun t => g t • 𝔈 1 := hg.smul contDiff_const
  have hψs : HasCompactSupport fun t => g t • 𝔈 1 := hgs.smul_right
  have hFψ := integrable_boundaryFourier_of_hasCompactSupport hψ hψs
  have hFψc := continuous_boundaryFourier_of_integrable
    (hψ.continuous.integrable_of_hasCompactSupport hψs)
  have hint : Integrable fun x => 𝕄 (ℭ (boundaryFourier (fun t => g t • 𝔈 1) x))
      (𝔈 (cliffordExpBoundary s x)) := by
    have hc : Continuous fun x => 𝕄 (ℭ (boundaryFourier (fun t => g t • 𝔈 1) x))
        (𝔈 (cliffordExpBoundary s x)) :=
      ((𝕄).continuous.comp ((ℭ).continuous.comp hFψc)).clm_apply
        (cliffordSmooth_cliffordExpBoundary s).continuous
    refine Integrable.mono' (((ℭ).toContinuousLinearMap.integrable_comp hFψ).norm.mul_const
      (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n))) hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    show _ ≤ ‖ℭ (boundaryFourier (fun t => g t • 𝔈 1) x)‖ *
      (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n))
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    have h2 := norm_cliffordExpBoundary_le s x
    calc ‖𝕄‖ * ‖ℭ (boundaryFourier (fun t => g t • 𝔈 1) x)‖ * ‖𝔈 (cliffordExpBoundary s x)‖
        ≤ ‖𝕄‖ * ‖ℭ (boundaryFourier (fun t => g t • 𝔈 1) x)‖ *
          (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n) := by gcongr
      _ = _ := by ring
  have h1 : ℭ (∫ x, 𝕄 (ℭ (boundaryFourier (fun t => g t • 𝔈 1) x))
      (𝔈 (cliffordExpBoundary s x))) =
      ∫ x, 𝕄 (𝔈 (cliffordExpProduct (-s) (List.finRange n).reverse x))
        (boundaryFourier (fun t => g t • 𝔈 1) x) := by
    show (ℭ).toContinuousLinearMap _ = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ℭ (𝕄 (ℭ (boundaryFourier (fun t => g t • 𝔈 1) x)) (𝔈 (cliffordExpBoundary s x))) = _
    rw [cliffordConjCoordinates_cliffordCoordMul,
      cliffordConjCoordinates_cliffordConjCoordinates, cliffordConjCoordinates_cliffordExpBoundary]
  have h2 := congrFun (boundaryFourierInv_boundaryFourier hψ hψs) s
  rw [boundaryFourierInv, ← h1] at h2
  rw [← cliffordConjCoordinates_cliffordConjCoordinates (((2 * Real.pi) ^ n)⁻¹ • _), map_smul,
    h2, map_smul, cliffordConjCoordinates_one]

/-- **The duality behind the inversion**: for `w` continuous and integrable with `Fw` integrable
and `g` a real test function, `∫ g F⁻¹(Fw) = ∫ g w`. Fubini twice moves the transforms onto `g`
(`integral_smul_boundaryFourierInv_eq`, `integral_cliffordCoordMul_boundaryFourier_eq`), where
`F⁻¹F g = g` (`boundaryFourierInv_boundaryFourier`) and Clifford conjugation exchanges the kernel
and the inverse kernel (`cliffordConj_cliffordExpBoundary`). -/
theorem integral_smul_boundaryFourierInv_boundaryFourier
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hwi : Integrable w) (hFi : Integrable (boundaryFourier w)) {g : EuclideanPoint n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    ∫ t, g t • boundaryFourierInv (boundaryFourier w) t = ∫ t, g t • w t := by
  have hψ : ContDiff ℝ ∞ fun t => g t • 𝔈 1 := hg.smul contDiff_const
  have hψs : HasCompactSupport fun t => g t • 𝔈 1 := hgs.smul_right
  have hFψ := integrable_boundaryFourier_of_hasCompactSupport hψ hψs
  have hFψc := continuous_boundaryFourier_of_integrable
    (hψ.continuous.integrable_of_hasCompactSupport hψs)
  rw [integral_smul_boundaryFourierInv_eq (continuous_boundaryFourier_of_integrable hwi) hFi
    hg.continuous hgs]
  simp only [integral_smul_invKernel_eq hg.continuous hgs]
  rw [integral_cliffordCoordMul_boundaryFourier_eq
    (G := fun x => ℭ (boundaryFourier (fun t => g t • 𝔈 1) x)) ((ℭ).continuous.comp hFψc)
    ((ℭ).toContinuousLinearMap.integrable_comp hFψ) hw hwi, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  show _ • 𝕄 _ (w s) = g s • w s
  rw [← smul_apply, ← map_smul, integral_conj_boundaryFourier_mul_kernel hg hgs s, map_smul,
    smul_apply, cliffordCoordMul_one_left]

/-- **Fourier inversion on `L¹`** [BDS82, 30.4, p. 247]: for `w` continuous and integrable on `ℝⁿ`
with `Fw` integrable, `F⁻¹(Fw) = w`, i.e.
`w(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) Fw(x) dx`. -/
theorem boundaryFourierInv_boundaryFourier_of_integrable
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hwi : Integrable w) (hFi : Integrable (boundaryFourier w)) :
    boundaryFourierInv (boundaryFourier w) = w := by
  have hc := continuous_boundaryFourierInv_of_integrable hFi
  have hae : ∀ᵐ t, boundaryFourierInv (boundaryFourier w) t - w t = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hc.sub hw).locallyIntegrable
      fun g hg hgs => ?_
    have h1 : Integrable fun t => g t • boundaryFourierInv (boundaryFourier w) t :=
      (hg.continuous.smul hc).integrable_of_hasCompactSupport hgs.smul_right
    have h2 : Integrable fun t => g t • w t :=
      (hg.continuous.smul hw).integrable_of_hasCompactSupport hgs.smul_right
    simp only [smul_sub]
    rw [integral_sub h1 h2, integral_smul_boundaryFourierInv_boundaryFourier hw hwi hFi hg hgs,
      sub_self]
  have h := (Continuous.ae_eq_iff_eq volume (hc.sub hw) continuous_const).1 hae
  funext t
  exact sub_eq_zero.1 (congrFun h t)

/-! ## The other order on `L¹` -/

theorem measurePreserving_pointReverse :
    MeasurePreserving (pointReverse (n := n)) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm) = pointReverse :=
    funext pointReverseEquiv_apply
  rwa [he] at h

theorem integrable_comp_pointReverse {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanPoint n → E} (hf : Integrable f) : Integrable fun x => f (pointReverse x) := by
  have he : ⇑(pointReverseEquiv n) = pointReverse := funext pointReverseEquiv_apply
  have h := (measurePreserving_pointReverse.integrable_comp_emb (f := pointReverse) (g := f)
    (by rw [← he]; exact (pointReverseEquiv n).measurableEmbedding)).2 hf
  exact h

theorem integrable_indexRevFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Integrable w) : Integrable (indexRevFun w) :=
  (indexRevCoord n).toContinuousLinearMap.integrable_comp (integrable_comp_pointReverse hw)

theorem continuous_indexRevFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Continuous w) : Continuous (indexRevFun w) :=
  (indexRevCoord n).continuous.comp (hw.comp continuous_pointReverse)

/-- `F(ρw(xₙ, …, x₁))(y) = (2π)ⁿ ρ(F⁻¹w(−yₙ, …, −y₁))`. -/
theorem boundaryFourier_indexRevFun_apply
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) (y : EuclideanPoint n) :
    boundaryFourier (indexRevFun w) y = ((2 * Real.pi) ^ n) •
      indexRevCoord n (boundaryFourierInv w (pointReverse (-y))) := by
  rw [boundaryFourierInv_apply_eq, map_smul, indexRevCoord_indexRevCoord, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]
  simp only [pointReverse_neg, pointReverse_pointReverse, neg_neg]

/-- **Fourier inversion on `L¹`, the other order** [BDS82, 30.4, p. 247]: for `w` continuous and
integrable on `ℝⁿ` with `F⁻¹w` integrable, `F(F⁻¹w) = w`. -/
theorem boundaryFourier_boundaryFourierInv_of_integrable
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hwi : Integrable w) (hFi : Integrable (boundaryFourierInv w)) :
    boundaryFourier (boundaryFourierInv w) = w := by
  refine boundaryFourier_boundaryFourierInv_of
    (boundaryFourierInv_boundaryFourier_of_integrable (continuous_indexRevFun hw)
      (integrable_indexRevFun hwi) ?_)
  rw [show boundaryFourier (indexRevFun w) = fun y => ((2 * Real.pi) ^ n) •
      indexRevCoord n (boundaryFourierInv w (pointReverse (-y))) from
    funext (boundaryFourier_indexRevFun_apply w)]
  exact (((indexRevCoord n).toContinuousLinearMap.integrable_comp
    (integrable_comp_pointReverse hFi)).comp_neg).smul ((2 * Real.pi) ^ n)

/-! ## Rapidly decreasing functions -/

/-- **The class `S_(r)(ℝⁿ; A)` of rapidly decreasing functions** [BDS82, 5.1, p. 32; 30.2,
p. 246], in coordinates: `w` is smooth and `|x^β ∂^α w(x)|` is bounded for all multi-indices,
given as lists of coordinates. -/
def IsRapidlyDecreasing (w : EuclideanPoint n → EuclideanCliffordCoordinates n) : Prop :=
  ContDiff ℝ ∞ w ∧ ∀ A L : List (Fin n), ∃ C, ∀ x,
    (L.map fun j => |x j|).prod * ‖coordPartialWord A w x‖ ≤ C

theorem coordPartialWord_cons (i : Fin n) (A : List (Fin n))
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    coordPartialWord (i :: A) w = fun x => lineDeriv ℝ (coordPartialWord A w) x (standardBasisVector i) :=
  rfl

@[deprecated (since := "2026-11-18")] alias iterLineDeriv_cons := coordPartialWord_cons

theorem coordPartialWord_append (A B : List (Fin n))
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    coordPartialWord (A ++ B) w = coordPartialWord A (coordPartialWord B w) := by
  simp only [coordPartialWord, List.foldr_append]

@[deprecated (since := "2026-11-18")] alias iterLineDeriv_append := coordPartialWord_append

theorem contDiff_coordPartialWord {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) : ∀ A : List (Fin n), ContDiff ℝ ∞ (coordPartialWord A w)
  | [] => hw
  | i :: A => by
    have ih := contDiff_coordPartialWord hw A
    have h : coordPartialWord (i :: A) w =
        fun x => fderiv ℝ (coordPartialWord A w) x (standardBasisVector i) := by
      funext x
      rw [coordPartialWord_cons]
      exact ((ih.differentiable (by simp)) x).lineDeriv_eq_fderiv
    rw [h]
    exact (ih.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

@[deprecated (since := "2026-11-18")] alias contDiff_iterLineDeriv := contDiff_coordPartialWord

theorem hasLineDerivAt_coordPartialWord {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) (i : Fin n) (A : List (Fin n)) (x : EuclideanPoint n) :
    HasLineDerivAt ℝ (coordPartialWord A w) (coordPartialWord (i :: A) w x) x
      (standardBasisVector i) := by
  rw [coordPartialWord_cons]
  exact (((contDiff_coordPartialWord hw A).differentiable (by simp)) x).lineDifferentiableAt
    |>.hasLineDerivAt

@[deprecated (since := "2026-11-18")]
alias hasLineDerivAt_iterLineDeriv := hasLineDerivAt_coordPartialWord

theorem IsRapidlyDecreasing.coordPartialWord {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : IsRapidlyDecreasing w) (B : List (Fin n)) :
    IsRapidlyDecreasing (coordPartialWord B w) :=
  ⟨contDiff_coordPartialWord hw.1 B, fun A L => by
    obtain ⟨C, hC⟩ := hw.2 (A ++ B) L
    exact ⟨C, fun x => by rw [← coordPartialWord_append]; exact hC x⟩⟩

/-- Bounds `|x^β| F(x) ≤ C` for every multi-index give `∏ᵢ (1 + xᵢ²) F(x) ≤ C`. -/
theorem exists_prod_one_add_sq_mul_le_of_forall {F : EuclideanPoint n → ℝ}
    (h : ∀ L : List (Fin n), ∃ C, ∀ x, (L.map fun j => |x j|).prod * F x ≤ C) :
    ∃ C, ∀ x, (∏ i, (1 + x i ^ 2)) * F x ≤ C := by
  choose C hC using fun S : Finset (Fin n) => h (S.toList ++ S.toList)
  refine ⟨∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, C S, fun x => ?_⟩
  have hexp : ∏ i, (1 + x i ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ S, x i ^ 2 := by
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add]
    simp
  rw [hexp, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  have hsq : ∏ i ∈ S, x i ^ 2 = ((S.toList ++ S.toList).map fun j => |x j|).prod := by
    rw [List.map_append, List.prod_append, Finset.prod_map_toList, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← sq, sq_abs]
  rw [hsq]
  exact hC S x

/-- A continuous function with `|x^β| ‖w(x)‖` bounded for every `β` is integrable. -/
theorem integrable_of_forall_prod_abs_mul_norm_le
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (h : ∀ L : List (Fin n), ∃ C, ∀ x, (L.map fun j => |x j|).prod * ‖w x‖ ≤ C) :
    Integrable w := by
  obtain ⟨C, hC⟩ := exists_prod_one_add_sq_mul_le_of_forall h
  refine (integrable_prod_inv_one_add_sq.const_mul C).mono' hw.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hpos : 0 < ∏ i, (1 + x i ^ 2) := Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hC x

theorem IsRapidlyDecreasing.integrable {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : IsRapidlyDecreasing w) : Integrable w :=
  integrable_of_forall_prod_abs_mul_norm_le hw.1.continuous (hw.2 [])

/-- **The hypercomplex Fourier transform of a rapidly decreasing function decreases rapidly**
[BDS82, 30.4, p. 247]: `|x^β Fw(x)|` is bounded for every multi-index `β`, by
`|xᵢ| |Fw| ≤ C |F(∂ᵢw) ∘ S|` [BDS82, 30.7 (i), p. 247] (`abs_mul_norm_boundaryFourier_le`). -/
theorem exists_prod_abs_mul_norm_boundaryFourier_le_of_isRapidlyDecreasing (L : List (Fin n)) :
    ∀ {u : EuclideanPoint n → EuclideanCliffordCoordinates n}, IsRapidlyDecreasing u →
      ∃ C, ∀ x, (L.map fun j => |x j|).prod * ‖boundaryFourier u x‖ ≤ C := by
  induction L with
  | nil =>
    intro u hu
    exact ⟨_, fun x => by simpa using norm_boundaryFourier_le hu.integrable x⟩
  | cons i L ih =>
    intro u hu
    have hu' := hu.coordPartialWord [i]
    obtain ⟨C, hC⟩ := ih hu'
    set e := 𝕄 (𝔈 (ι (euclideanQuadraticForm n) (standardBasisVector i)))
    refine ⟨‖e‖ * C, fun x => ?_⟩
    have h1 := abs_mul_norm_boundaryFourier_le i hu.integrable hu'.integrable
      (fun t => hasLineDerivAt_coordPartialWord hu.1 i [] t) x
    set y := coordReflect (Finset.univ.filter (· < i)) x
    have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
      congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
    have hP : 0 ≤ (L.map fun j => |x j|).prod :=
      List.prod_nonneg fun a ha => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
    rw [List.map_cons, List.prod_cons]
    calc |x i| * (L.map fun j => |x j|).prod * ‖boundaryFourier u x‖
        = (L.map fun j => |x j|).prod * (|x i| * ‖boundaryFourier u x‖) := by ring
      _ ≤ (L.map fun j => |x j|).prod * (‖e‖ * ‖boundaryFourier (coordPartialWord [i] u) y‖) :=
          mul_le_mul_of_nonneg_left h1 hP
      _ = ‖e‖ * ((L.map fun j => |y j|).prod * ‖boundaryFourier (coordPartialWord [i] u) y‖) := by
          rw [hprod]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

theorem IsRapidlyDecreasing.integrable_boundaryFourier
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    Integrable (boundaryFourier w) :=
  integrable_of_forall_prod_abs_mul_norm_le (continuous_boundaryFourier_of_integrable hw.integrable)
    fun L => exists_prod_abs_mul_norm_boundaryFourier_le_of_isRapidlyDecreasing L hw

/-- **`F⁻¹ F w = w` on `S_(r)(ℝⁿ; A)`** [BDS82, 30.4, p. 247]. -/
theorem IsRapidlyDecreasing.boundaryFourierInv_boundaryFourier
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    boundaryFourierInv (boundaryFourier w) = w :=
  boundaryFourierInv_boundaryFourier_of_integrable hw.1.continuous hw.integrable
    hw.integrable_boundaryFourier

/-! ## The reversal of the coordinates on `S_(r)(ℝⁿ; A)` -/

theorem pointReverse_add_smul (x v : EuclideanPoint n) (s : ℝ) :
    pointReverse (x + s • v) = pointReverse x + s • pointReverse v := rfl

/-- `∂ᵢ (ρw(xₙ, …, x₁)) = ρ(∂ₙ₊₁₋ᵢ w)(xₙ, …, x₁)`. -/
theorem lineDeriv_indexRevFun {g : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hg : Differentiable ℝ g) (i : Fin n) (x : EuclideanPoint n) :
    lineDeriv ℝ (indexRevFun g) x (standardBasisVector i) =
      indexRevFun (fun y => lineDeriv ℝ g y (standardBasisVector (Fin.rev i))) x := by
  have h := ((hg (pointReverse x)).lineDifferentiableAt
    (v := standardBasisVector (Fin.rev i))).hasLineDerivAt
  have h2 := HasLineDerivAt.clm_apply_left (indexRevCoord n).toContinuousLinearMap h
  refine HasLineDerivAt.lineDeriv ?_
  unfold HasLineDerivAt at h2 ⊢
  simp only [indexRevFun, pointReverse_add_smul, pointReverse_standardBasisVector]
  exact h2

theorem coordPartialWord_indexRevFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) : ∀ A : List (Fin n),
      coordPartialWord A (indexRevFun w) = indexRevFun (coordPartialWord (A.map Fin.rev) w)
  | [] => rfl
  | i :: A => by
    funext x
    have ih := coordPartialWord_indexRevFun hw A
    rw [coordPartialWord_cons, ih]
    show lineDeriv ℝ (indexRevFun (coordPartialWord (A.map Fin.rev) w)) x (standardBasisVector i) = _
    rw [lineDeriv_indexRevFun ((contDiff_coordPartialWord hw _).differentiable (by simp))]
    rfl

@[deprecated (since := "2026-11-18")]
alias iterLineDeriv_indexRevFun := coordPartialWord_indexRevFun

theorem IsRapidlyDecreasing.indexRevFun {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : IsRapidlyDecreasing w) : IsRapidlyDecreasing (indexRevFun w) := by
  refine ⟨contDiff_indexRevFun hw.1, fun A L => ?_⟩
  obtain ⟨C, hC⟩ := hw.2 (A.map Fin.rev) (L.map Fin.rev)
  set K := ‖(indexRevCoord n).toContinuousLinearMap‖
  refine ⟨K * C, fun x => ?_⟩
  rw [coordPartialWord_indexRevFun hw.1]
  have hprod : (L.map fun j => |x j|).prod =
      ((L.map Fin.rev).map fun j => |pointReverse x j|).prod := by
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp [pointReverse]
  have hP : 0 ≤ (L.map fun j => |x j|).prod :=
    List.prod_nonneg fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact abs_nonneg _
  set v := CliffordAnalysis.coordPartialWord (A.map Fin.rev) w
  have hn : ‖CliffordAnalysis.indexRevFun v x‖ ≤ K * ‖v (pointReverse x)‖ :=
    (indexRevCoord n).toContinuousLinearMap.le_opNorm _
  calc (L.map fun j => |x j|).prod * ‖CliffordAnalysis.indexRevFun v x‖
      ≤ (L.map fun j => |x j|).prod * (K * ‖v (pointReverse x)‖) :=
        mul_le_mul_of_nonneg_left hn hP
    _ = K * (((L.map Fin.rev).map fun j => |pointReverse x j|).prod *
          ‖v (pointReverse x)‖) := by rw [hprod]; ring
    _ ≤ K * C := mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem IsRapidlyDecreasing.integrable_boundaryFourierInv
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    Integrable (boundaryFourierInv w) := by
  rw [show boundaryFourierInv w = fun t => ((2 * Real.pi) ^ n)⁻¹ •
      indexRevCoord n (boundaryFourier (CliffordAnalysis.indexRevFun w) (-pointReverse t)) from
    funext (boundaryFourierInv_apply_eq w)]
  exact ((indexRevCoord n).toContinuousLinearMap.integrable_comp (integrable_comp_pointReverse
    hw.indexRevFun.integrable_boundaryFourier.comp_neg)).smul ((2 * Real.pi) ^ n)⁻¹

/-- **`F F⁻¹ w = w` on `S_(r)(ℝⁿ; A)`** [BDS82, 30.4, p. 247]. -/
theorem IsRapidlyDecreasing.boundaryFourier_boundaryFourierInv
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    boundaryFourier (boundaryFourierInv w) = w :=
  boundaryFourier_boundaryFourierInv_of_integrable hw.1.continuous hw.integrable
    hw.integrable_boundaryFourierInv

/-! ## Smoothness of the transforms -/

theorem eq_sum_smul_standardBasisVector (h : EuclideanPoint n) :
    h = ∑ i, h i • standardBasisVector i := by
  funext j
  simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]

/-- `∂ᵢ` of the kernel in `x`: `tᵢ eᵢ exp(t₁(S x)₁e₁) ⋯ exp(tₙ(S x)ₙeₙ)`, `S = S₁ ⋯ Sᵢ₋₁`. -/
theorem fderiv_cliffordExpBoundary_apply (t x : EuclideanPoint n) (i : Fin n) :
    fderiv ℝ (fun x => 𝔈 (cliffordExpBoundary t x)) x (standardBasisVector i) =
      t i • 𝔈 (𝔢 i * cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x)) := by
  have hd := ((cliffordSmooth_cliffordExpBoundary t).differentiable (by simp)) x
  have hl : HasDerivAt (fun r : ℝ => x + r • standardBasisVector i) (standardBasisVector i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (standardBasisVector i)).const_add x
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt hl (by simp)
  have h2 := hasDerivAt_cliffordExpBoundary_line i t x 0
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

/-- The derivative of `x ↦ ∫ exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) u(t) dt` under the integral, written out. -/
def boundaryFourierDerivIntegrand (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (x t : EuclideanPoint n) : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  ∑ i, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
    (𝕄 (𝔈 (𝔢 i)) (𝕄 (𝔈 (cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x)))
      (t i • u t)))

theorem hasFDerivAt_boundaryFourier_integrand
    (u : EuclideanPoint n → EuclideanCliffordCoordinates n) (x t : EuclideanPoint n) :
    HasFDerivAt (fun y => 𝕄 (𝔈 (cliffordExpBoundary t y)) (u t))
      (boundaryFourierDerivIntegrand u x t) x := by
  have hd := ((cliffordSmooth_cliffordExpBoundary t).differentiable (by simp)) x
  refine (((𝕄).flip (u t)).hasFDerivAt.comp x hd.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h => ?_
  rw [ContinuousLinearMap.comp_apply, eq_sum_smul_standardBasisVector h, map_sum, map_sum]
  simp only [map_smul, fderiv_cliffordExpBoundary_apply, boundaryFourierDerivIntegrand,
    sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.flip_apply,
    euclideanCliffordCoordinateEquiv_mul, ← cliffordMulCoord_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply]
  simp [standardBasisVector, Pi.single_apply, smul_smul, mul_comm]

theorem norm_boundaryFourierDerivIntegrand_le
    (u : EuclideanPoint n → EuclideanCliffordCoordinates n) (x t : EuclideanPoint n) :
    ‖boundaryFourierDerivIntegrand u x t‖ ≤
      ∑ i, unitMulBound n * (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) *
        ‖t i • u t‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le_one i)).trans ?_
  refine ((𝕄 (𝔈 (𝔢 i))).le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul (norm_unitMul_le i) ?_ (by positivity) unitMulBound_nonneg
  refine ((𝕄).le_opNorm₂ _ _).trans ?_
  gcongr
  exact norm_cliffordExpBoundary_le t _

theorem smulRightL_proj_apply (i : Fin n) (v : EuclideanCliffordCoordinates n) :
    ContinuousLinearMap.smulRightL ℝ (EuclideanPoint n) (EuclideanCliffordCoordinates n)
      (ContinuousLinearMap.proj i) v =
      (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight v := by
  ext h; simp

theorem integrable_proj_smulRight (i : Fin n)
    {g : EuclideanPoint n → EuclideanCliffordCoordinates n} (hg : Integrable g) :
    Integrable fun t =>
      (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight (g t) := by
  have h := (ContinuousLinearMap.smulRightL ℝ (EuclideanPoint n) (EuclideanCliffordCoordinates n)
    (ContinuousLinearMap.proj i)).integrable_comp hg
  simp only [smulRightL_proj_apply] at h
  exact h

theorem integral_proj_smulRight (i : Fin n)
    {g : EuclideanPoint n → EuclideanCliffordCoordinates n} (hg : Integrable g) :
    ∫ t, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight (g t) =
      (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight (∫ t, g t) := by
  have h := (ContinuousLinearMap.smulRightL ℝ (EuclideanPoint n) (EuclideanCliffordCoordinates n)
    (ContinuousLinearMap.proj i)).integral_comp_comm hg
  simp only [smulRightL_proj_apply] at h
  exact h

theorem integral_boundaryFourierDerivIntegrand
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu1 : ∀ i, Integrable fun t => t i • u t) (x : EuclideanPoint n) :
    ∫ t, boundaryFourierDerivIntegrand u x t =
      ∑ i, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
        (𝕄 (𝔈 (𝔢 i)) (boundaryFourier (fun t => t i • u t)
          (coordReflect (Finset.univ.filter (· < i)) x))) := by
  have hint : ∀ i, Integrable fun t => 𝕄 (𝔈 (𝔢 i))
      (𝕄 (𝔈 (cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x)))
        (t i • u t)) := fun i =>
    (𝕄 (𝔈 (𝔢 i))).integrable_comp (integrable_boundaryFourier_integrand (hu1 i) _)
  unfold boundaryFourierDerivIntegrand
  rw [integral_finsetSum _ fun i _ => integrable_proj_smulRight i (hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_proj_smulRight i (hint i),
    (𝕄 (𝔈 (𝔢 i))).integral_comp_comm (integrable_boundaryFourier_integrand (hu1 i) _),
    boundaryFourier]

/-- **The derivative of `Fu`** [BDS82, 30.7 (iv), p. 248], as a Fréchet derivative: for `u` and
`tᵢu` integrable, `DFu(x) h = ∑ᵢ hᵢ eᵢ F(tᵢu)(S₁ ⋯ Sᵢ₋₁ x)`. -/
theorem hasFDerivAt_boundaryFourier {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Integrable u) (hu1 : ∀ i, Integrable fun t => t i • u t) (x : EuclideanPoint n) :
    HasFDerivAt (boundaryFourier u)
      (∑ i, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
        (𝕄 (𝔈 (𝔢 i)) (boundaryFourier (fun t => t i • u t)
          (coordReflect (Finset.univ.filter (· < i)) x)))) x := by
  rw [← integral_boundaryFourierDerivIntegrand hu1 x]
  have hS : ∀ i, Integrable fun t =>
      (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
      (𝕄 (𝔈 (𝔢 i)) (𝕄 (𝔈 (cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x)))
        (t i • u t))) := fun i => integrable_proj_smulRight i
      ((𝕄 (𝔈 (𝔢 i))).integrable_comp (integrable_boundaryFourier_integrand (hu1 i) _))
  have hmeas : AEStronglyMeasurable (boundaryFourierDerivIntegrand u x) volume := by
    have h := Finset.aestronglyMeasurable_sum (μ := volume) Finset.univ
      (f := fun i t => (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
        (𝕄 (𝔈 (𝔢 i)) (𝕄 (𝔈 (cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x)))
          (t i • u t)))) fun i _ => (hS i).1
    have he : boundaryFourierDerivIntegrand u x = ∑ i, fun t =>
        (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
          (𝕄 (𝔈 (𝔢 i)) (𝕄 (𝔈 (cliffordExpBoundary t
            (coordReflect (Finset.univ.filter (· < i)) x))) (t i • u t))) := by
      funext t
      rw [Finset.sum_apply]
      rfl
    rw [he]
    exact h
  obtain ⟨bd, hbd⟩ : ∃ bd : EuclideanPoint n → ℝ, bd = fun t => ∑ i, unitMulBound n *
      (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) * ‖t i • u t‖ := ⟨_, rfl⟩
  have hb : Integrable bd := by
    rw [hbd]; exact integrable_finsetSum _ fun i _ => (hu1 i).norm.const_mul _
  have hle : ∀ t y, ‖boundaryFourierDerivIntegrand u y t‖ ≤ bd t := fun t y => by
    rw [hbd]; exact norm_boundaryFourierDerivIntegrand_le u y t
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (x₀ := x)
    (s := univ)
    (F := fun y t => 𝕄 (𝔈 (cliffordExpBoundary t y)) (u t))
    (F' := fun y t => boundaryFourierDerivIntegrand u y t)
    (bound := bd)
    Filter.univ_mem (Eventually.of_forall fun y => (integrable_boundaryFourier_integrand hu y).1)
    (integrable_boundaryFourier_integrand hu x) hmeas
    (Eventually.of_forall fun t y _ => hle t y)
    hb (Eventually.of_forall fun t y _ => hasFDerivAt_boundaryFourier_integrand u y t)
  exact h

theorem contDiff_coordReflect (s : Finset (Fin n)) : ContDiff ℝ ∞ (coordReflect (n := n) s) := by
  refine contDiff_pi.2 fun j => ?_
  by_cases hj : j ∈ s
  · simp only [coordReflect, hj, ite_true]; exact (contDiff_apply ℝ (fun _ => ℝ) j).neg
  · simp only [coordReflect, hj, ite_false]; exact contDiff_apply ℝ (fun _ => ℝ) j

/-- `t ↦ (∏_{j ∈ L} tⱼ) u(t)` integrable for every list `L`: all moments of `u` are finite. -/
def HasIntegrableMoments (u : EuclideanPoint n → EuclideanCliffordCoordinates n) : Prop :=
  ∀ L : List (Fin n), Integrable fun t => (L.map fun j => t j).prod • u t

theorem HasIntegrableMoments.coord_smul {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : HasIntegrableMoments u) (i : Fin n) : HasIntegrableMoments fun t => t i • u t := by
  intro L
  refine (hu (i :: L)).congr (Eventually.of_forall fun t => ?_)
  simp only [List.map_cons, List.prod_cons, smul_smul, mul_comm]

/-- **The transform of a function with integrable moments is smooth** [BDS82, 30.4, p. 247; 30.7
(iv), p. 248]: every derivative is a transform, `∂ᵢFu = eᵢ S₁ ⋯ Sᵢ₋₁ F(tᵢu)`. -/
theorem contDiff_boundaryFourier :
    ∀ (m : ℕ) {u : EuclideanPoint n → EuclideanCliffordCoordinates n},
    HasIntegrableMoments u → ContDiff ℝ m (boundaryFourier u)
  | 0, u, hu => contDiff_zero.2 (continuous_boundaryFourier_of_integrable (by simpa using hu []))
  | m + 1, u, hu => by
    have hu0 : Integrable u := by simpa using hu []
    have hu1 : ∀ i, Integrable fun t => t i • u t := fun i => by simpa using hu [i]
    have hfd : fderiv ℝ (boundaryFourier u) = fun x =>
        ∑ i, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
          (𝕄 (𝔈 (𝔢 i)) (boundaryFourier (fun t => t i • u t)
            (coordReflect (Finset.univ.filter (· < i)) x))) :=
      funext fun x => (hasFDerivAt_boundaryFourier hu0 hu1 x).fderiv
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast]
    refine contDiff_succ_iff_fderiv.2 ⟨fun x => (hasFDerivAt_boundaryFourier hu0 hu1 x)
      |>.differentiableAt, fun h => by simp at h, ?_⟩
    rw [hfd]
    refine ContDiff.sum fun i _ => contDiff_const.smulRight ?_
    exact (𝕄 (𝔈 (𝔢 i))).contDiff.comp ((contDiff_boundaryFourier m (hu.coord_smul i)).comp
      ((contDiff_coordReflect _).of_le (by exact_mod_cast le_top)))

theorem contDiff_boundaryFourier_infty {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : HasIntegrableMoments u) : ContDiff ℝ ∞ (boundaryFourier u) :=
  contDiff_infty.2 fun m => contDiff_boundaryFourier m hu

theorem list_prod_map_abs (L : List (Fin n)) (t : EuclideanPoint n) :
    |(L.map fun j => t j).prod| = (L.map fun j => |t j|).prod := by
  induction L with
  | nil => simp
  | cons j L ih => simp [abs_mul, ih]

theorem IsRapidlyDecreasing.hasIntegrableMoments
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    HasIntegrableMoments w := fun L => by
  refine integrable_of_forall_prod_abs_mul_norm_le
    ((continuous_list_prod L fun j _ => continuous_apply j).smul hw.1.continuous) fun L' => ?_
  · obtain ⟨C, hC⟩ := hw.2 [] (L' ++ L)
    refine ⟨C, fun t => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, list_prod_map_abs, ← mul_assoc, ← List.prod_append,
      ← List.map_append]
    exact hC t

/-- **`F⁻¹w` is smooth for `w` rapidly decreasing** [BDS82, 30.4, p. 247]. -/
theorem IsRapidlyDecreasing.contDiff_boundaryFourierInv
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    ContDiff ℝ ∞ (boundaryFourierInv w) := by
  rw [show boundaryFourierInv w = fun t => ((2 * Real.pi) ^ n)⁻¹ •
      indexRevCoord n (boundaryFourier (CliffordAnalysis.indexRevFun w) (-pointReverse t)) from
    funext (boundaryFourierInv_apply_eq w)]
  have hR : ContDiff ℝ ∞ fun t : EuclideanPoint n => -pointReverse t :=
    (contDiff_pi.2 fun j => contDiff_apply ℝ (fun _ => ℝ) (Fin.rev j)).neg
  exact (contDiff_const (c := ((2 * Real.pi) ^ n)⁻¹)).smul ((indexRevCoord n).contDiff.comp
    ((contDiff_boundaryFourier_infty hw.indexRevFun.hasIntegrableMoments).comp hR))

/-! ### The order of the directional derivatives -/

/-- Two directional derivatives of a smooth function commute: `∂ᵢ ∂ⱼ g = ∂ⱼ ∂ᵢ g`, by the symmetry
of the second derivative. -/
theorem coordPartialWord_cons_cons {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) (i j : Fin n) (A : List (Fin n)) :
    coordPartialWord (i :: j :: A) w = coordPartialWord (j :: i :: A) w := by
  have hg := contDiff_coordPartialWord hw A
  have hd : ∀ k : Fin n, coordPartialWord (k :: A) w =
      fun x => fderiv ℝ (coordPartialWord A w) x (standardBasisVector k) := fun k => by
    funext x
    rw [coordPartialWord_cons]
    exact ((hg.differentiable (by simp)) x).lineDeriv_eq_fderiv
  have hdd : ∀ k : Fin n, Differentiable ℝ (coordPartialWord (k :: A) w) := fun k =>
    (contDiff_coordPartialWord hw (k :: A)).differentiable (by simp)
  funext x
  show lineDeriv ℝ (coordPartialWord (j :: A) w) x (standardBasisVector i) =
    lineDeriv ℝ (coordPartialWord (i :: A) w) x (standardBasisVector j)
  rw [(hdd j x).lineDeriv_eq_fderiv, (hdd i x).lineDeriv_eq_fderiv, hd j, hd i]
  exact ClassicalAnalysis.fderiv_fderiv_apply_comm hg (by simp) x _ _

@[deprecated (since := "2026-11-18")] alias iterLineDeriv_cons_cons := coordPartialWord_cons_cons

/-- **Derivatives as ordered lists are derivatives by multi-indices**: for a smooth `w`, the
iterated directional derivative along a list of coordinate directions depends only on the list up
to permutation, that is on how often each direction occurs. -/
theorem coordPartialWord_perm {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) {A B : List (Fin n)} (h : A.Perm B) :
    coordPartialWord A w = coordPartialWord B w := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    funext y
    rw [coordPartialWord_cons, coordPartialWord_cons, ih]
  | swap x y l => exact coordPartialWord_cons_cons hw y x l
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[deprecated (since := "2026-11-18")] alias iterLineDeriv_perm := coordPartialWord_perm

theorem coordPartialWord_eq_of_count_eq {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) {A B : List (Fin n)} (h : ∀ i, A.count i = B.count i) :
    coordPartialWord A w = coordPartialWord B w :=
  coordPartialWord_perm hw (List.perm_iff_count.2 h)

@[deprecated (since := "2026-11-18")]
alias iterLineDeriv_eq_of_count_eq := coordPartialWord_eq_of_count_eq

end CliffordAnalysis
