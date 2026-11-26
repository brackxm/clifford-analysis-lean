/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.TemperedCliffordProduct

/-!
# Convolutions and products of signumdistributions, and their Hilbert transform

[Bra24b, §§6–7]. The convolution of a signumdistribution and a distribution, and the product of a
signumdistribution and a distribution, are defined through the associated distributions
[Bra24b, Definitions 5–6]: `(ωS) ∗ T = ω(S ∗ T)`, `S ∗ (ωT) = ω(S ∗ T)`, `(ωS) ∗ (ωT) = −S ∗ T`,
and the same for `·` with `ξ`; here with the genuine convolutions and products of
`Distribution/TemperedCliffordProduct.lean`, as predicates on the signumdistributions
(`IsSConvolutionL`, `IsSConvolutionR`, `IsSConvolutionLR`, `IsSProductL`, `IsSProductR`,
`IsSProductLR`). The Hilbert transform `H[T] = H ∗ T` (Definition 7, `IsHilbertD`) and its
signum-partner `H[ˢU] = ωH[(−ω)ˢU]` (Definition 8, `IsHilbertS`).

* Examples 21–25, Proposition 9;
* `isHilbertD_iff` — **(8)** `F[H[T]] = iξ · F[T]`; `IsHilbertD.involutive` — `H[H[T]] = T`;
  `IsHilbertD.diracD` — `H[∂T] = ∂H[T]`; Examples 26–29 and the diagram of p. 24.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions SchwartzMap FourierTransform Pointwise

namespace CliffordAnalysis

open ClassicalAnalysis MeasureTheory

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## Definitions 5 and 6 -/

/-- **[Bra24b, Definition 5 (i)]**: `ˢU ∗ T = ˢV` means `ˢU^∧ ∗ T = ˢV^∧`, i.e.
`(ωS) ∗ T = ω(S ∗ T)`. -/
def IsSConvolutionL (U : CliffordSignum m) (T : CliffordDist m) (V : CliffordSignum m) : Prop :=
  IsConvolutionD (wedge U) T (wedge V)

/-- **[Bra24b, Definition 5 (ii)]**: `S ∗ (ωT) = ω(S ∗ T)`. -/
def IsSConvolutionR (S : CliffordDist m) (U V : CliffordSignum m) : Prop :=
  IsConvolutionD S (wedge U) (wedge V)

/-- **[Bra24b, Definition 5 (iii)]**: `(ωS) ∗ (ωT) = −S ∗ T`. -/
def IsSConvolutionLR (U U' : CliffordSignum m) (W : CliffordDist m) : Prop :=
  IsConvolutionD (wedge U) (wedge U') (-W)

/-- **[Bra24b, Definition 6 (i)]**: `(ξU) · V = ξ(U · V)`. -/
def IsSProductL (U : CliffordSignum m) (V : CliffordDist m) (W : CliffordSignum m) : Prop :=
  IsProductD (wedge U) V (wedge W)

/-- **[Bra24b, Definition 6 (ii)]**: `U · (ξV) = ξ(U · V)`. -/
def IsSProductR (U : CliffordDist m) (V W : CliffordSignum m) : Prop :=
  IsProductD U (wedge V) (wedge W)

/-- **[Bra24b, Definition 6 (iii)]**: `(ξU) · (ξV) = −U · V`. -/
def IsSProductLR (U V : CliffordSignum m) (W : CliffordDist m) : Prop :=
  IsProductD (wedge U) (wedge V) (-W)

/-- **[Bra24b, Definition 5]**, on associated signumdistributions. -/
theorem isSConvolution_vee_iff (S T W : CliffordDist m) :
    (IsSConvolutionL (vee S) T (vee W) ↔ IsConvolutionD S T W) ∧
      (IsSConvolutionR S (vee T) (vee W) ↔ IsConvolutionD S T W) ∧
      (IsSConvolutionLR (vee S) (vee T) (-W) ↔ IsConvolutionD S T W) := by
  simp only [IsSConvolutionL, IsSConvolutionR, IsSConvolutionLR, wedge_vee, neg_neg, and_self]

/-- **[Bra24b, Definition 6]**, on associated signumdistributions. -/
theorem isSProduct_vee_iff (U V W : CliffordDist m) :
    (IsSProductL (vee U) V (vee W) ↔ IsProductD U V W) ∧
      (IsSProductR U (vee V) (vee W) ↔ IsProductD U V W) ∧
      (IsSProductLR (vee U) (vee V) (-W) ↔ IsProductD U V W) := by
  simp only [IsSProductL, IsSProductR, IsSProductLR, wedge_vee, neg_neg, and_self]

/-! ## The functions `ξ`, `iξ`, `y`, `ρ` and their products -/

/-- `y = y·1 = U_1`. -/
theorem vecMulD_oneD_eq_distU (hm : 0 < m) : vecMulD (oneD m) = distU m 1 := by
  rw [← distT_zero_eq_oneD hm, vecMulD_distT, zero_add]

/-- `ξ(x)² = −1` for `x ≠ 0`. -/
theorem distU_zero_fun_mul_self {x : 𝔼} (hx : x ≠ 0) :
    (∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j) * (∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j) =
      (-1 : ComplexClifford m) := by
  rw [sum_smul_cliffordE_mul_sum fun j k => by push_cast; ring]
  have hr : ∑ j, (x j / ‖x‖) * (x j / ‖x‖) = 1 := by
    simp_rw [div_mul_div_comm, ← sq]
    rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at hc ⊢
  rw [hc, neg_one_smul]

/-- `ξ(x)y(x) = −|x|` for `x ≠ 0`. -/
theorem distU_zero_fun_mul_vecMul_fun {x : 𝔼} (hx : x ≠ 0) :
    (∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j) * (∑ j, ((x j : ℝ) : ℂ) • cliffordE j) =
      (-((‖x‖ : ℝ) : ℂ)) • (1 : ComplexClifford m) := by
  rw [sum_smul_cliffordE_mul_sum fun j k => by push_cast; ring]
  have hr : ∑ j, (x j / ‖x‖) * x j = ‖x‖ := by
    simp_rw [div_mul_eq_mul_div, ← sq]
    rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, sq,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hx)]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at hc ⊢
  rw [hc]

/-- `y(x)ξ(x) = ξ(x)y(x)`. -/
theorem vecMul_fun_mul_distU_zero_fun_comm (x : 𝔼) :
    (∑ j, ((x j : ℝ) : ℂ) • cliffordE j) * (∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j) =
      (∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j) *
        (∑ j, ((x j : ℝ) : ℂ) • (cliffordE j : ComplexClifford m)) := by
  rw [sum_smul_cliffordE_mul_sum fun j k => by push_cast; ring,
    sum_smul_cliffordE_mul_sum fun j k => by push_cast; ring]
  simp only [mul_comm]

/-- **`iξ` is the function `i x/|x|`.** -/
theorem isFunctionD_I_distU_zero (hm : 0 < m) :
    IsFunctionD (Complex.I • distU m 0)
      (fun x => Complex.I • ∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j) :=
  (isFunctionD_distU_zero hm).smul _

/-- **A product of `iξ` and a function `q` is genuine**, the function `iξq`. -/
theorem isProductD_I_distU_zero_of_isFunctionD (hm : 0 < m) {Q R : CliffordDist m}
    {q r : 𝔼 → ComplexClifford m} (hQ : IsFunctionD Q q) (hR : IsFunctionD R r)
    (hr : r =ᵐ[volume] fun x => (Complex.I • ∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j) * q x) :
    IsProductD (Complex.I • distU m 0) Q R :=
  isProductD_of_isFunctionD_bounded (isFunctionD_I_distU_zero hm) hQ (hR.congr_ae hr)
    (fun ℓ => by
      simpa only [map_smul, smul_eq_mul] using
        (aestronglyMeasurable_dual_distU_zero_fun ℓ).const_mul Complex.I)
    (fun ℓ => by
      obtain ⟨C, hC⟩ := exists_norm_dual_distU_zero_fun_le ℓ
      exact ⟨C, fun x => by
        rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
        exact hC x⟩)

/-- **`yT` is the function `yt`** when `T` is the function `t`. -/
theorem isFunctionD_vecMulD (hm : 0 < m) {T : CliffordDist m} {t : 𝔼 → ComplexClifford m}
    (h : IsFunctionD T t) :
    IsFunctionD (vecMulD T) (fun x => (∑ j, ((x j : ℝ) : ℂ) • cliffordE j) * t x) :=
  (isProductD_vecMulD_oneD h.1).isFunctionD (isFunctionD_vecMulD_oneD hm) h

/-- **A product of `2πρ` and a function `q` is genuine**, the function `2π|x|q`. -/
theorem isProductD_two_pi_distT_one_of_isFunctionD (hm : 0 < m) {Q R : CliffordDist m}
    {q r : 𝔼 → ComplexClifford m} (hQ : IsFunctionD Q q) (hR : IsFunctionD R r)
    (hr : r =ᵐ[volume] fun x => ((2 * Real.pi * ‖x‖ : ℝ) : ℂ) • q x) :
    IsProductD ((2 * Real.pi : ℂ) • distT m 1) Q R := by
  refine isProductD_of_isFunctionD ((isFunctionD_distT_one hm).smul _) hQ
    (hR.congr_ae (hr.trans (Filter.Eventually.of_forall fun x => ?_))) fun I J φ => ?_
  · simp only [smul_mul_assoc, one_mul, smul_smul]
    push_cast
    ring_nf
  · refine ((integrable_norm_mul_of_isFunctionDist (hQ.2 ((complexCliffordBasisC m).coord J))
      φ).const_mul
      ((2 * Real.pi : ℂ) * (complexCliffordBasisC m).coord I 1)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_smul, smul_eq_mul]
    ring

/-- The constant of [Bra24b, Example 29]:
`−(2/a_{m+1})π^{m/2+1}Γ(−1/2)/Γ((m + 1)/2) = 2π`. -/
theorem hilbert_constant_eq :
    -((2 / sphereArea (m + 1) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ ((m : ℂ) / 2 + 1) *
      Complex.Gamma (-1 / 2) / Complex.Gamma (((m : ℂ) + 1) / 2)) = 2 * Real.pi := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hΓ : Complex.Gamma (((m : ℂ) + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hP : (Real.pi : ℂ) ^ (((m : ℂ) + 1) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hπ h.1
  have hpow : (Real.pi : ℂ) ^ ((m : ℂ) / 2 + 1) =
      (Real.pi : ℂ) ^ (((m : ℂ) + 1) / 2) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hπ]
    ring_nf
  have hG : Complex.Gamma (-1 / 2) = -2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := Complex.Gamma_add_one (-1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, Complex.Gamma_one_half_eq] at h
    linear_combination 2 * h
  have hsq : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.pi := by
    rw [← Complex.cpow_add _ _ hπ]
    norm_num
  rw [two_div_sphereArea_succ, hilbertConst_euclidean, hpow, hG]
  field_simp
  linear_combination hsq

/-! ## Examples 21–25 -/

/-- **[Bra24b, Example 21]**: `(ωδ) ∗ T = ω(δ ∗ T) = ωT = δ ∗ (ωT)` and `(ωδ) ∗ (ωT) = −T`. -/
theorem isSConvolution_vee_deltaD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsConvolutionD (deltaD m) T T ∧ IsSConvolutionL (vee (deltaD m)) T (vee T) ∧
      IsSConvolutionR (deltaD m) (vee T) (vee T) ∧
      IsSConvolutionLR (vee (deltaD m)) (vee T) (-T) := by
  have h := isConvolutionD_deltaD hT
  exact ⟨h, (isSConvolution_vee_iff _ _ _).1.2 h, (isSConvolution_vee_iff _ _ _).2.1.2 h,
    (isSConvolution_vee_iff _ _ _).2.2.2 h⟩

/-- **[Bra24b, Example 22]**: `ωH = Γ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`, and
`(ωH) ∗ T = ω(H ∗ T) = H ∗ (ωT)`: `(H, H)` is a signum-pair. -/
theorem isSConvolution_vee_hilbertKernelD (T W : CliffordDist m) :
    vee (hilbertKernelD m) = hilbertConst 𝔼 • signumT m (-m) ∧
      (IsConvolutionD (hilbertKernelD m) T W ↔
        IsSConvolutionL (vee (hilbertKernelD m)) T (vee W)) ∧
      (IsConvolutionD (hilbertKernelD m) T W ↔
        IsSConvolutionR (hilbertKernelD m) (vee T) (vee W)) := by
  refine ⟨?_, (isSConvolution_vee_iff _ _ _).1.symm, (isSConvolution_vee_iff _ _ _).2.1.symm⟩
  rw [hilbertKernelD, map_smul, vee_distU, smul_neg, neg_smul, neg_neg]

/-- **[Bra24b, Example 23]**: `ˢξ · V = ξV`, `ˢξ = 1^∨`, for tempered `V`. -/
theorem isSProductL_vee_oneD {V : CliffordDist m} (hV : IsTemperedD V) :
    IsSProductL (vee (oneD m)) V (vee V) := by
  unfold IsSProductL
  rw [wedge_vee, wedge_vee]
  exact isProductD_oneD hV

/-- **[Bra24b, Example 24]**: `F⁻¹[−ξ] = iH`, `ˢ1 · V = −ξ(ξ · V)` (when `ξ · V` exists),
`ˢ1 · ξ = ˢξ` and `ˢ1 · 1 = ˢ1`, `ˢ1 = ˢT_0 = (−ξ)^∨`. -/
theorem isSProductL_signumT_zero (hm : 0 < m) :
    fourierInvD (-distU m 0) = Complex.I • hilbertKernelD m ∧
      (∀ V P : CliffordDist m, IsProductD (distU m 0) V P →
        IsSProductL (signumT m 0) V (-vee P)) ∧
      IsSProductL (signumT m 0) (distU m 0) (vee (oneD m)) ∧
      IsSProductL (signumT m 0) (oneD m) (signumT m 0) := by
  have hU := isTemperedD_distU_zero hm
  refine ⟨fourierInvD_neg_distU_zero hm, fun V P h => ?_, ?_, ?_⟩ <;>
    simp only [IsSProductL, wedge_signumT, map_neg, wedge_vee]
  · simpa only [neg_one_smul] using h.smul_left (-1)
  · simpa only [neg_one_smul, neg_neg] using (isProductD_distU_zero_self hm).smul_left (-1)
  · exact isProductD_oneD_right hU.neg

/-- **[Bra24b, Example 25]**: `ˢρ · ξ = ˢy`, `ˢρ = (−y)^∨ = ˢT_1`, `ˢy = ρ^∨ = ˢU_1`. -/
theorem isSProductL_signumT_one_distU_zero (hm : 0 < m) :
    IsSProductL (signumT m 1) (distU m 0) (signumU m 1) := by
  have h := (isProductD_vecMulD_oneD_distU_zero hm).smul_left (-1)
  rw [vecMulD_oneD_eq_distU hm, neg_one_smul, neg_one_smul, neg_neg] at h
  simpa only [IsSProductL, wedge_signumT, wedge_signumU] using h

/-! ## Proposition 9 -/

/-- **[Bra24b, Proposition 9 (i)]**: for a genuine `S ∗ T = W`:
`G[(ωS) ∗ T] = G[S ∗ (ωT)] = G[ω(S ∗ T)] = G[ωS] · F[T] = F[S] · G[ωT]`. -/
theorem signumFourierD_isConvolutionD {S T W : CliffordDist m} (h : IsConvolutionD S T W) :
    IsSConvolutionL (vee S) T (vee W) ∧ IsSConvolutionR S (vee T) (vee W) ∧
      signumFourierD (vee W) = vee (fourierD W) ∧
      IsSProductL (signumFourierD (vee S)) (fourierD T) (signumFourierD (vee W)) ∧
      IsSProductR (fourierD S) (signumFourierD (vee T)) (signumFourierD (vee W)) := by
  refine ⟨(isSConvolution_vee_iff S T W).1.2 h, (isSConvolution_vee_iff S T W).2.1.2 h,
    signumFourierD_vee W, ?_, ?_⟩ <;>
    simpa only [IsSProductL, IsSProductR, signumFourierD_vee, wedge_vee] using h.2.2.2

/-- **[Bra24b, Proposition 9 (ii)]**: `F[(ωS) ∗ (ωT)] = −F[S] · F[T]`. -/
theorem fourierD_isSConvolutionLR {S T V : CliffordDist m}
    (h : IsSConvolutionLR (vee S) (vee T) V) :
    IsProductD (fourierD S) (fourierD T) (-fourierD V) := by
  have h' : IsConvolutionD S T (-V) := by simpa only [IsSConvolutionLR, wedge_vee] using h
  have hV : IsTemperedD V := by simpa only [neg_neg] using h'.2.2.1.neg
  have := h'.2.2.2
  rwa [fourierD_neg hV] at this

/-! ## §7: the Hilbert transform -/

/-- **[Bra24b, Definition 7]**: `W = H[T] = H ∗ T`, a genuine convolution. -/
def IsHilbertD (T W : CliffordDist m) : Prop := IsConvolutionD (hilbertKernelD m) T W

/-- **[Bra24b, (8)]**: `F[H[T]] = F[H] · F[T] = iξ · F[T]`. -/
theorem isHilbertD_iff (hm : 0 < m) (T W : CliffordDist m) :
    IsHilbertD T W ↔
      IsTemperedD T ∧ IsTemperedD W ∧
        IsProductD (Complex.I • distU m 0) (fourierD T) (fourierD W) := by
  unfold IsHilbertD IsConvolutionD
  rw [fourierD_hilbertKernelD hm]
  exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨isTemperedD_hilbertKernelD hm, h⟩⟩

/-- **[Bra24b, §7]**: `H[δ] = H`. -/
theorem isHilbertD_deltaD (hm : 0 < m) : IsHilbertD (deltaD m) (hilbertKernelD m) :=
  isConvolutionD_deltaD_right (isTemperedD_hilbertKernelD hm)

/-- **[Bra24b, §7]**: `H[H] = H ∗ H = δ`, (7). -/
theorem isHilbertD_hilbertKernelD (hm : 0 < m) : IsHilbertD (hilbertKernelD m) (deltaD m) :=
  isConvolutionD_hilbertKernelD hm

/-- **[Bra24b, §7]: `H[H[T]] = T`**, for `T` whose Fourier transform is a function. -/
theorem IsHilbertD.involutive (hm : 0 < m) {T W W' : CliffordDist m}
    {t : 𝔼 → ComplexClifford m} (hF : IsFunctionD (fourierD T) t) (h : IsHilbertD T W)
    (h' : IsHilbertD W W') : W' = T := by
  have hP := ((isHilbertD_iff hm T W).1 h).2.2
  have hW := hP.isFunctionD (isFunctionD_I_distU_zero hm) hF
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine h'.unique ((isHilbertD_iff hm W T).2 ⟨h.2.2.1, h.2.1,
    isProductD_I_distU_zero_of_isFunctionD hm hW hF ?_⟩)
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, distU_zero_fun_mul_self hx,
    Complex.I_mul_I, neg_one_mul, neg_one_smul, neg_neg]

/-- **[Bra24b, §7]: `H[∂T] = ∂H[T]`**, for `T` whose Fourier transform is a function. -/
theorem IsHilbertD.diracD (hm : 0 < m) {T W : CliffordDist m} {t : 𝔼 → ComplexClifford m}
    (hF : IsFunctionD (fourierD T) t) (h : IsHilbertD T W) :
    IsHilbertD (diracD T) (diracD W) := by
  have hT := h.2.1
  have hW := h.2.2.1
  have hWf := ((isHilbertD_iff hm T W).1 h).2.2.isFunctionD (isFunctionD_I_distU_zero hm) hF
  refine (isHilbertD_iff hm _ _).2 ⟨hT.diracD, hW.diracD, ?_⟩
  rw [fourierD_diracD hT, fourierD_diracD hW]
  refine (isProductD_I_distU_zero_of_isFunctionD hm (isFunctionD_vecMulD hm hF)
    (isFunctionD_vecMulD hm hWf) (Filter.Eventually.of_forall fun x => ?_)).smul_right _
  simp only [smul_mul_assoc, mul_smul_comm, ← mul_assoc, vecMul_fun_mul_distU_zero_fun_comm]

/-- **[Bra24b, §7]**: `H[∂δ] = H ∗ ∂δ = H∂ = −Γ((m + 1)/2)/π^{(m+1)/2} T_{−m−1}`, with
`F[H[∂δ]] = F[H] · F[∂δ] = iξ · 2πiy = 2πρ`: the Fourier symbol of `H∂ = ∂H` is `2πρ`. -/
theorem isHilbertD_diracD_deltaD (hm : 0 < m) :
    IsHilbertD (diracD (deltaD m)) ((-hilbertConst 𝔼) • distT m (-m - 1)) ∧
      diracD (hilbertKernelD m) = (-hilbertConst 𝔼) • distT m (-m - 1) ∧
      rightDiracD (hilbertKernelD m) = (-hilbertConst 𝔼) • distT m (-m - 1) ∧
      fourierD ((-hilbertConst 𝔼) • distT m (-m - 1)) = (2 * Real.pi : ℂ) • distT m 1 ∧
      IsProductD (Complex.I • distU m 0) ((2 * Real.pi * Complex.I) • vecMulD (oneD m))
        ((2 * Real.pi : ℂ) • distT m 1) ∧
      IsProductD (distU m 0) (vecMulD (oneD m)) (-distT m 1) :=
  ⟨isConvolutionD_hilbertKernelD_diracD_deltaD hm, diracD_hilbertKernelD,
    rightDiracD_hilbertKernelD, fourierD_hilbertDiracKernel hm,
    isProductD_I_distU_zero_vecMulD hm, isProductD_distU_zero_vecMulD_oneD hm⟩

/-- **[Bra24b, Definition 8]**: `H[ˢU] = ωH[(−ω)ˢU]`, the Hilbert transform of a
signumdistribution. -/
def IsHilbertS (U V : CliffordSignum m) : Prop := IsHilbertD (wedge U) (wedge V)

theorem isHilbertS_vee_iff (T W : CliffordDist m) :
    IsHilbertS (vee T) (vee W) ↔ IsHilbertD T W := by
  rw [IsHilbertS, wedge_vee, wedge_vee]

/-- **[Bra24b, Example 26]**: `H[ωδ] = ωH[δ] = ωH = Γ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`,
`G[ωH] = ξF[H] = ξiξ = (−i)ˢ1`, and for `H[T] = W`, `G[H[ωT]] = (−i)ˢ1 · F[T] = iξ · (ξF[T])`. -/
theorem isHilbertS_vee_deltaD (hm : 0 < m) :
    IsHilbertS (vee (deltaD m)) (vee (hilbertKernelD m)) ∧
      vee (hilbertKernelD m) = hilbertConst 𝔼 • signumT m (-m) ∧
      signumFourierD (vee (hilbertKernelD m)) = (-Complex.I) • signumT m 0 ∧
      ∀ T W : CliffordDist m, IsHilbertD T W →
        IsHilbertS (vee T) (vee W) ∧
        IsSProductL ((-Complex.I) • signumT m 0) (fourierD T) (signumFourierD (vee W)) ∧
        IsSProductR (Complex.I • distU m 0) (signumFourierD (vee T)) (signumFourierD (vee W)) := by
  have hv := (isSConvolution_vee_hilbertKernelD (deltaD m) (deltaD m)).1
  have hG : signumFourierD (vee (hilbertKernelD m)) = (-Complex.I) • signumT m 0 := by
    rw [signumFourierD_vee, fourierD_hilbertKernelD hm, map_smul, vee_distU, smul_neg, neg_smul]
  refine ⟨(isHilbertS_vee_iff _ _).2 (isHilbertD_deltaD hm), hv, hG,
    fun T W h => ⟨(isHilbertS_vee_iff _ _).2 h, ?_, ?_⟩⟩ <;>
    simpa only [IsSProductL, IsSProductR, signumFourierD_vee, wedge_vee, map_smul, map_neg,
      wedge_signumT, smul_neg, neg_smul, neg_neg] using ((isHilbertD_iff hm T W).1 h).2.2

/-- **[Bra24b, Example 27]**: `ξ · 1 = ξ`, `ξ · ˢξ = −ˢ1`, `ξξ = −ˢ1`, and the diagram of `δ`:
`F[δ] = 1`, `H[δ] = H`, `iξ · 1 = iξ`, `G[ωδ] = ˢξ`, `iξ · ˢξ = (−i)ˢ1 = G[ωH]`. -/
theorem hilbert_diagram_deltaD (hm : 0 < m) :
    IsProductD (distU m 0) (oneD m) (distU m 0) ∧
      IsSProductR (distU m 0) (vee (oneD m)) (-signumT m 0) ∧
      vee (distU m 0) = -signumT m 0 ∧
      fourierD (deltaD m) = oneD m ∧ IsHilbertD (deltaD m) (hilbertKernelD m) ∧
      IsProductD (Complex.I • distU m 0) (oneD m) (Complex.I • distU m 0) ∧
      signumFourierD (vee (deltaD m)) = vee (oneD m) ∧
      IsSProductR (Complex.I • distU m 0) (vee (oneD m)) ((-Complex.I) • signumT m 0) ∧
      signumFourierD (vee (hilbertKernelD m)) = (-Complex.I) • signumT m 0 := by
  have hU := isTemperedD_distU_zero hm
  refine ⟨isProductD_distU_zero_oneD hm, ?_, vee_distU 0, fourierD_deltaD, isHilbertD_deltaD hm,
    isProductD_oneD_right (hU.smul _), signumFourierD_vee_deltaD, ?_,
    (isHilbertS_vee_deltaD hm).2.2.1⟩
  · simpa only [IsSProductR, wedge_vee, map_neg, wedge_signumT, neg_neg] using
      isProductD_distU_zero_oneD hm
  · simpa only [IsSProductR, wedge_vee, map_smul, map_neg, wedge_signumT, smul_neg, neg_smul,
      neg_neg] using isProductD_oneD_right (hU.smul Complex.I)

/-- **[Bra24b, Example 28]**: the diagram of `H`: `H[H] = δ`, `F[H] = iξ`, `iξ · iξ = 1`,
`iξ · (−i)ˢ1 = ˢξ`. -/
theorem hilbert_diagram_hilbertKernelD (hm : 0 < m) :
    IsHilbertD (hilbertKernelD m) (deltaD m) ∧
      fourierD (hilbertKernelD m) = Complex.I • distU m 0 ∧
      IsProductD (Complex.I • distU m 0) (Complex.I • distU m 0) (oneD m) ∧
      IsSProductR (Complex.I • distU m 0) ((-Complex.I) • signumT m 0) (vee (oneD m)) :=
  ⟨isHilbertD_hilbertKernelD hm, fourierD_hilbertKernelD hm, isProductD_I_distU_zero hm, by
    simpa only [IsSProductR, wedge_vee, map_smul, map_neg, wedge_signumT, smul_neg, neg_smul,
      neg_neg] using isProductD_I_distU_zero hm⟩

/-- **[Bra24b, Example 29]**: the diagram of `∂δ`: `ξ · y = −ρ`, `ξ · ˢρ = ˢy`, `F[∂δ] = 2πiy`,
`H[∂δ] = ∂H = −(2/a_{m+1})T_{−m−1}`, `iξ · 2πiy = 2πρ`, `G[−∂_rδ] = −2πiˢρ`,
`ω∂H = −(2/a_{m+1})ˢU_{−m−1}`, `G[ω∂H] = 2πˢy`, `iξ · (−2πiˢρ) = 2πˢy`; and the direct computation
`G[−(2/a_{m+1})ˢU_{−m−1}] = −(2/a_{m+1})π^{m/2+1}Γ(−1/2)/Γ((m + 1)/2) ˢU_1 = 2πˢU_1`. -/
theorem hilbert_diagram_diracD_deltaD (hm : 0 < m) :
    IsProductD (distU m 0) (vecMulD (oneD m)) (-distT m 1) ∧
      IsSProductR (distU m 0) (signumT m 1) (signumU m 1) ∧
      fourierD (diracD (deltaD m)) = (2 * Real.pi * Complex.I) • vecMulD (oneD m) ∧
      IsHilbertD (diracD (deltaD m)) (diracD (hilbertKernelD m)) ∧
      diracD (hilbertKernelD m) = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1) ∧
      IsProductD (Complex.I • distU m 0) ((2 * Real.pi * Complex.I) • vecMulD (oneD m))
        ((2 * Real.pi : ℂ) • distT m 1) ∧
      signumFourierD (-vee (-diracD (deltaD m))) = (-(2 * Real.pi * Complex.I)) • signumT m 1 ∧
      vee (diracD (hilbertKernelD m)) =
        (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • signumU m (-m - 1) ∧
      signumFourierD (vee (diracD (hilbertKernelD m))) = (2 * Real.pi : ℂ) • signumU m 1 ∧
      IsSProductR (Complex.I • distU m 0) ((-(2 * Real.pi * Complex.I)) • signumT m 1)
        ((2 * Real.pi : ℂ) • signumU m 1) ∧
      signumFourierD ((-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • signumU m (-m - 1)) =
        (-((2 / sphereArea (m + 1) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ ((m : ℂ) / 2 + 1) *
          Complex.Gamma (-1 / 2) / Complex.Gamma (((m : ℂ) + 1) / 2))) • signumU m 1 ∧
      -((2 / sphereArea (m + 1) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ ((m : ℂ) / 2 + 1) *
          Complex.Gamma (-1 / 2) / Complex.Gamma (((m : ℂ) + 1) / 2)) = 2 * Real.pi := by
  have hU1 := vecMulD_oneD_eq_distU hm
  have hc := two_div_sphereArea_succ (m := m)
  have hs : ∀ l : ℕ, -(m : ℂ) - 1 ≠ -(m : ℂ) - 2 * l := ClassicalAnalysis.neg_natCast_sub_one_ne_sub_two_mul
  have hs' : ∀ l : ℕ, -(m : ℂ) - 1 ≠ 2 * l := fun l h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hTm : IsTemperedS (signumU m (-m - 1)) := by
    rw [IsTemperedS, wedge_signumU]
    exact isTemperedD_distT hm hs
  have hkey := signumFourierD_signumU hm hs hs'
  rw [show -(-(m : ℂ) - 1) - m / 2 = m / 2 + 1 by ring,
    show (-(m : ℂ) - 1 + m) / 2 = -1 / 2 by ring,
    show -(-(m : ℂ) - 1) / 2 = ((m : ℂ) + 1) / 2 by ring,
    show -(-(m : ℂ) - 1) - m = 1 by ring] at hkey
  have hdH : diracD (hilbertKernelD m) =
      (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1) := by
    rw [diracD_hilbertKernelD, hc]
  refine ⟨isProductD_distU_zero_vecMulD_oneD hm, ?_, fourierD_diracD_deltaD, ?_, hdH,
    isProductD_I_distU_zero_vecMulD hm, ?_, ?_, ?_, ?_, ?_, hilbert_constant_eq⟩
  · have h := (isProductD_distU_zero_vecMulD_oneD hm).smul_right (-1)
    rw [hU1, neg_one_smul, neg_one_smul, neg_neg] at h
    simpa only [IsSProductR, wedge_signumT, wedge_signumU] using h
  · rw [diracD_hilbertKernelD]
    exact isConvolutionD_hilbertKernelD_diracD_deltaD hm
  · rw [signumFourierD_neg (by rw [IsTemperedS, wedge_vee]; exact isTemperedD_deltaD.diracD.neg),
      (signumFourierD_radialDerivD_deltaD hm).2.2.2, neg_smul]
  · rw [hdH, map_smul, vee_distT]
  · rw [signumFourierD_vee, diracD_hilbertKernelD, fourierD_hilbertDiracKernel hm, map_smul,
      vee_distT]
  · have h := isProductD_I_distU_zero_vecMulD hm
    rw [hU1] at h
    simpa only [IsSProductR, map_smul, map_neg, wedge_signumT, wedge_signumU, smul_neg, neg_smul,
      neg_neg] using h
  · rw [signumFourierD_smul hTm, hkey, smul_smul]

/-- **[Bra24b, §7], the diagram of p. 24**, for `T` whose Fourier transform is a function and
`H[T] = W`: `F[H[T]] = iξ · F[T]`, `G[ωT] = ξF[T]`, `G[H[ωT]] = (−i)ˢ1 · F[T]`,
`F[∂T] = 2πiyF[T]`, `H[∂T] = ∂H[T] = H∂ ∗ T` (the operator `(−Δ)^{1/2}`), `F[∂H[T]] = 2πρ · F[T]`,
`G[ω∂T] = −2πiˢρ · F[T]` and `G[ω∂H[T]] = 2πˢy · F[T]`. -/
theorem hilbert_diagram (hm : 0 < m) {T W : CliffordDist m} {t : 𝔼 → ComplexClifford m}
    (hF : IsFunctionD (fourierD T) t) (h : IsHilbertD T W) :
    IsProductD (Complex.I • distU m 0) (fourierD T) (fourierD W) ∧
      signumFourierD (vee T) = vee (fourierD T) ∧
      IsSProductL ((-Complex.I) • signumT m 0) (fourierD T) (signumFourierD (vee W)) ∧
      fourierD (diracD T) = (2 * Real.pi * Complex.I) • vecMulD (fourierD T) ∧
      IsHilbertD (diracD T) (diracD W) ∧
      IsConvolutionD ((-hilbertConst 𝔼) • distT m (-m - 1)) T (diracD W) ∧
      IsProductD ((2 * Real.pi : ℂ) • distT m 1) (fourierD T) (fourierD (diracD W)) ∧
      IsSProductL ((-(2 * Real.pi * Complex.I)) • signumT m 1) (fourierD T)
        (signumFourierD (vee (diracD T))) ∧
      IsSProductL ((2 * Real.pi : ℂ) • signumU m 1) (fourierD T)
        (signumFourierD (vee (diracD W))) := by
  have hT := h.2.1
  have hW := h.2.2.1
  have hP := ((isHilbertD_iff hm T W).1 h).2.2
  have hWf := hP.isFunctionD (isFunctionD_I_distU_zero hm) hF
  have hD := IsHilbertD.diracD hm hF h
  have hU1 := vecMulD_oneD_eq_distU hm
  have hprod : IsProductD ((2 * Real.pi : ℂ) • distT m 1) (fourierD T) (fourierD (diracD W)) := by
    rw [fourierD_diracD hW]
    refine isProductD_two_pi_distT_one_of_isFunctionD hm hF
      ((isFunctionD_vecMulD hm hWf).smul (2 * Real.pi * Complex.I)) ?_
    have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, vecMul_fun_mul_distU_zero_fun_comm,
      distU_zero_fun_mul_vecMul_fun hx, one_mul, smul_smul]
    congr 1
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * ((‖x‖ : ℝ) : ℂ))) * Complex.I_sq
  refine ⟨hP, signumFourierD_vee T, ?_, fourierD_diracD hT, hD,
    ⟨isTemperedD_hilbertDiracKernel hm, hT, hW.diracD, ?_⟩, hprod, ?_, ?_⟩
  · simpa only [IsSProductL, signumFourierD_vee, wedge_vee, map_smul, map_neg, wedge_signumT,
      smul_neg, neg_smul, neg_neg] using hP
  · rw [fourierD_hilbertDiracKernel hm]
    exact hprod
  · have h1 := (isProductD_vecMulD_oneD hT.fourierD).smul_left (2 * Real.pi * Complex.I)
    rw [hU1] at h1
    simpa only [IsSProductL, signumFourierD_vee, wedge_vee, map_smul, map_neg, wedge_signumT,
      smul_neg, neg_smul, neg_neg, fourierD_diracD hT] using h1
  · simpa only [IsSProductL, signumFourierD_vee, wedge_vee, map_smul, wedge_signumU] using hprod

end CliffordAnalysis
