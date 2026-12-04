/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletRotationParseval
public import ClassicalAnalysis.Fourier.PolynomialMoments

/-!
# Normalizations of the continuous wavelet transform

The one-dimensional continuous wavelet transform of [BS01, §1] and [BDeSS03b, §I] is stated as the
case `m = 1` of `Transform/CliffordWaveletTransform.lean`, where the constant `C` of a mother wavelet
admissible in the library's sense (`CliffordWaveletAdmissible`) is `∫₀^∞ |𝓕ψ(aξ)|² da/a`, the same for
`ξ > 0` and `ξ < 0`.  This file relates `C` to the sources' constant `C_ψ = ∫ |ψ̂(u)|²/|u| du`, in the
normalization `ψ̂(u) = ∫ e^{−ixu} ψ(x) dx` (`cliffordHat`) and in the unitary one
`(2π)^{−1/2} ψ̂`, and proves the corrected forms of the sources' displays.

## Main results

* `CliffordWaveletAdmissible.integral_norm_sq_cliffordHat_div` — for `m ≥ 1`,
  `∫ |ψ̂(u)|²/|u|ᵐ du = a_m C`, `a_m = σ(S^{m−1})`; for `m = 1`, `a_1 = 2` (`sphereArea_one`), so
  `C_ψ = 2C` and, unitarily, `C_ψ = C/π` (`integral_norm_sq_unitary_cliffordHat_div_one`);
* `cliffordWaveletTransform_eq_unitaryHat` — `T_ψ f(a, b) = a^{m/2} ∫ e^{i⟨b, u⟩} ψ̂_u(au)† f̂_u(u) du`
  with the unitary transforms `ψ̂_u = (2π)^{−m/2} ψ̂`;
* `cliffordWaveletTransform_eq_convolution_reflect` — `T_ψ f(a, ·) = h^{a,0} ⋆ f`, `h(x) = ψ(−x)†`;
* `cliffordWaveletBracket_eq_smul` — with any constant `C'` in place of `C`,
  `[T_ψ f, T_ψ g]_{C'} = (C/C') ∫ f† g`; so the Parseval formula, the reconstruction and the reproducing
  property fail for `C' ≠ C` (`not_forall_cliffordWaveletBracket_eq_of_ne`,
  `not_forall_cliffordWaveletReconstruction_of_ne`, `not_forall_cliffordWaveletReproducing_of_ne`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Set
open scoped RealInnerProductSpace ENNReal Convolution

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-! ## The admissibility constant in polar coordinates -/

/-- `a_1 = σ(S⁰) = 2`. -/
theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea, sphereMeasure_real_univ, show ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  norm_num

/-- **Polar coordinates for `|h(u)|²/|u|ᵐ`**: `∫ |h(u)|²/|u|ᵐ du = ∫_{S^{m−1}} ∫₀^∞ |h(rη)|² dr/r dσ(η)`. -/
theorem lintegral_norm_sq_div_eq_sphere_Ioi (hm : 0 < m) {h : E → V} (hc : Continuous h) :
    ∫⁻ u, ENNReal.ofReal (‖h u‖ ^ 2 / ‖u‖ ^ m) =
      ∫⁻ η, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖h (r • (η : E))‖ ^ 2)) ∂sphereMeasure m := by
  rw [lintegral_eq_lintegral_unitSphere_Ioi (F := fun u => ENNReal.ofReal (‖h u‖ ^ 2 / ‖u‖ ^ m)) hm
    (ENNReal.measurable_ofReal.comp ((hc.norm.pow 2).measurable.div (measurable_norm.pow_const m)))]
  refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  rw [← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_eq_abs, abs_of_pos hr0,
    mem_unitSphere_iff.1 ω.2, mul_one]
  congr 1
  rw [show r ^ m = r ^ (m - 1) * r by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]]
  field_simp

/-- The scalar part of the admissibility condition: `∫₀^∞ a⁻¹ |𝓕ψ(aξ)|² da = C`, `ξ ≠ 0`. -/
theorem CliffordWaveletAdmissible.integral_inv_mul_norm_sq {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) {ξ : E} (hξ : ξ ≠ 0) :
    ∫ a in Ioi (0 : ℝ), a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2 = C := by
  have h := congrArg (cliffordEmptyCoordL m) (hψ.integral_eq ξ hξ)
  rw [← (cliffordEmptyCoordL m).integral_comp_comm (integrableOn_cliffordCoordMul_dagger hψ hξ)] at h
  simp only [ContinuousLinearMap.map_smul_of_tower, cliffordEmptyCoordL_apply, cliffordCoordMul_dagger_self_empty,
    cliffordC_one_empty, Complex.real_smul, mul_one, ← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem CliffordWaveletAdmissible.nonneg (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) :
    0 ≤ C := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  rw [← hψ.integral_inv_mul_norm_sq hξ]
  exact setIntegral_nonneg measurableSet_Ioi fun a ha => mul_nonneg (inv_nonneg.2 (le_of_lt ha)) (by positivity)

/-- `∫₀^∞ |ψ̂(rη)|² dr/r = C` for `η ≠ 0`, the source's Fourier transform. -/
theorem CliffordWaveletAdmissible.lintegral_cliffordHat {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    {η : E} (hη : η ≠ 0) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • η)‖ ^ 2) = ENNReal.ofReal C := by
  have h2π : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  have hF : ∀ r : ℝ, cliffordHat ψ (r • η) = 𝓕 ψ (((2 * π)⁻¹ * r) • η) := fun r => by
    rw [fourier_eq_cliffordHat, smul_smul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h1 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • η)‖ ^ 2) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * ENNReal.ofReal (‖𝓕 ψ (((2 * π)⁻¹ * r) • η)‖ ^ 2) :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
      rw [hF, ENNReal.ofReal_mul (inv_nonneg.2 (le_of_lt hr))]
  rw [h1, lintegral_Ioi_ofReal_inv_mul_comp_mul (fun r => ENNReal.ofReal (‖𝓕 ψ (r • η)‖ ^ 2)) h2π,
    ← hψ.integral_inv_mul_norm_sq hη, ofReal_integral_eq_lintegral_ofReal (hψ.integrableOn η hη)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => mul_nonneg (inv_nonneg.2 (le_of_lt ha))
        (by positivity))]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => (ENNReal.ofReal_mul (inv_nonneg.2 (le_of_lt hr))).symm

/-- **`∫ |ψ̂(u)|²/|u|ᵐ du = a_m C`** for a mother wavelet admissible with constant `C`, `m ≥ 1`
(integrable). -/
theorem CliffordWaveletAdmissible.integral_norm_sq_cliffordHat_div (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) :
    Integrable (fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) ∧
      ∫ u : E, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m = sphereArea m * C := by
  have hc : Continuous (cliffordHat ψ) := by
    have : cliffordHat ψ = fun u => 𝓕 ψ ((2 * π)⁻¹ • u) := funext fun u => by
      rw [fourier_eq_cliffordHat, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]
    rw [this]
    exact (𝓕 ψ).continuous.comp (continuous_const_smul _)
  have hL : ∫⁻ u, ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) = sphereMeasure m univ * ENNReal.ofReal C := by
    rw [lintegral_norm_sq_div_eq_sphere_Ioi hm hc]
    have hη : ∀ η : unitSphere m, (η : E) ≠ 0 := fun η h => by
      have := mem_unitSphere_iff.1 η.2
      rw [h, norm_zero] at this
      exact zero_ne_one this
    simp_rw [fun η : unitSphere m => hψ.lintegral_cliffordHat (hη η)]
    rw [lintegral_const, mul_comm]
  have hmeas : AEStronglyMeasurable (fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) volume :=
    ((hc.norm.pow 2).measurable.div (measurable_norm.pow_const m)).aestronglyMeasurable
  have hI : Integrable (fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun u => Real.eNorm_eq_ofReal (by positivity), hL]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u => by positivity) hmeas, hL,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hψ.nonneg hm)]
  rfl

/-- **The sources' constant on the line**: for `m = 1`, `∫ |ψ̂(u)|²/|u| du = 2C` and, in the unitary
normalization, `∫ |(2π)^{−1/2} ψ̂(u)|²/|u| du = C/π`. -/
theorem integral_norm_sq_unitary_cliffordHat_div_one {ψ : 𝓢(EuclideanSpace ℝ (Fin 1), CliffordCoordVec 1)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) :
    ∫ u : EuclideanSpace ℝ (Fin 1), ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ 1 = 2 * C ∧
      ∫ u : EuclideanSpace ℝ (Fin 1), ‖((2 * π) ^ (-(1 : ℝ) / 2)) • cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ 1 = C / π := by
  have h := (hψ.integral_norm_sq_cliffordHat_div one_pos).2
  rw [sphereArea_one] at h
  refine ⟨h, ?_⟩
  have h2 : ((2 * π) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * π)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * π) _),
    mul_pow, h2, mul_div_assoc]
  rw [integral_const_mul, h]
  field_simp

/-! ## The Fourier and convolution forms -/

/-- **The frequency form with the unitary Fourier transform** `ψ̂_u = (2π)^{−m/2} ψ̂`:
`T_ψ f(a, b) = a^{m/2} ∫ e^{i⟨b, u⟩} ψ̂_u(a u)† f̂_u(u) du`, `a > 0`. -/
theorem cliffordWaveletTransform_eq_unitaryHat (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ f a b = (a ^ ((m : ℝ) / 2)) • ∫ u, Complex.exp (Complex.I * ⟪b, u⟫) •
      cliffordCoordMul (cliffordDagger m (((2 * π) ^ (-(m : ℝ) / 2)) • cliffordHat ψ (a • u)))
        (((2 * π) ^ (-(m : ℝ) / 2)) • cliffordHat f u) := by
  rw [(cliffordWaveletTransform_eq_cliffordHat_dilate ψ f ha b).1]
  have h2 : (2 * π) ^ (-(m : ℝ) / 2) * (2 * π) ^ (-(m : ℝ) / 2) = ((2 * π) ^ m)⁻¹ := by
    rw [← Real.rpow_add (by positivity), show -(m : ℝ) / 2 + -(m : ℝ) / 2 = -((m : ℕ) : ℝ) by ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hpt : ∀ u, Complex.exp (Complex.I * ⟪b, u⟫) •
      cliffordCoordMul (cliffordDagger m (((2 * π) ^ (-(m : ℝ) / 2)) • cliffordHat ψ (a • u)))
        (((2 * π) ^ (-(m : ℝ) / 2)) • cliffordHat f u) = (((2 * π) ^ m)⁻¹ : ℝ) • (Complex.exp (Complex.I * ⟪b, u⟫) •
      cliffordCoordMul (cliffordDagger m (cliffordHat ψ (a • u))) (cliffordHat f u)) := fun u => by
    rw [map_smul, cliffordCoordMul_real_smul_left, cliffordCoordMul_real_smul_right, smul_smul, h2, smul_comm]
  simp_rw [hpt]
  rw [integral_smul, smul_smul, div_eq_mul_inv]

/-- **The convolution form** of [BS01, §1]: `T_ψ f(a, b) = (h^{a,0} ⋆ f)(b)` with `h(x) = ψ(−x)†`,
`a > 0`, the convolution that of the product of `ℂ_m`. -/
theorem cliffordWaveletTransform_eq_convolution_reflect (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ f a b =
      ((fun t => cliffordWaveletFamily (fun x => cliffordDagger m (ψ (-x))) a 0 t) ⋆[cliffordCoordMulL m, volume]
        (f : E → V)) b := by
  rw [cliffordWaveletTransform_eq_convolution ψ f ha b, SchwartzMap.convolution_apply, convolution_def,
    convolution_def, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [cliffordWaveletKernel_apply, cliffordWaveletFamily, sub_zero,
    ContinuousLinearMap.map_smul_of_tower (cliffordCoordMulL m), neg_smul]
  rfl

/-! ## The constant of the Parseval formula -/

/-- An admissible wavelet with `C ≠ 0` is not zero. -/
theorem CliffordWaveletAdmissible.ne_zero (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (hC : C ≠ 0) : ψ ≠ 0 := by
  rintro rfl
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  have h := hψ.integral_inv_mul_norm_sq hξ
  simp at h
  exact hC h.symm

/-- `v = r v` with `v_∅ ≠ 0` forces `r = 1`. -/
theorem eq_one_of_eq_real_smul_self {v : V} {r : ℝ} (hv : v ∅ ≠ 0) (h : v = r • v) : r = 1 := by
  have h2 := congrArg (fun w : V => w ∅) h
  simp only [PiLp.smul_apply, Complex.real_smul] at h2
  have h3 : ((r : ℝ) : ℂ) = 1 := mul_right_cancel₀ hv ((one_mul _).trans h2).symm
  exact_mod_cast h3

/-- **`[T_ψ f, T_ψ g]_{C'} = (C/C') ∫ f† g`** for any constant `C'`. -/
theorem cliffordWaveletBracket_eq_smul (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (C' : ℝ) (f g : 𝓢(E, V)) :
    cliffordWaveletBracket C' (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      (C'⁻¹ * C) • ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [cliffordWaveletBracket, integral_integral_cliffordWaveletTransform_pairing hm hψ f g, smul_smul]

/-- **The Parseval formula fails with a wrong constant**: for `C > 0` and `C' ≠ C`,
`[T_ψ f, T_ψ g]_{C'} = ∫ f† g` does not hold for all Schwartz `f`, `g`. -/
theorem not_forall_cliffordWaveletBracket_eq_of_ne (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : 0 < C) {C' : ℝ} (hC' : C' ≠ C) :
    ¬ ∀ f g : 𝓢(E, V), cliffordWaveletBracket C' (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      ∫ x, cliffordPairingC m (f x) (g x) := by
  intro h
  have h1 := (cliffordWaveletBracket_eq_smul hm hψ C' ψ ψ).symm.trans (h ψ ψ)
  have h4 := eq_one_of_eq_real_smul_self (integral_cliffordPairingC_self_empty_ne_zero (hψ.ne_zero hm hC.ne')) h1.symm
  have hC'0 : C' ≠ 0 := by rintro rfl; simp at h4
  exact hC' (by field_simp at h4; linarith)

/-- **The reconstruction formula fails with a wrong constant**: for `C > 0` and `C' ≠ C`,
`C'^{−1} ∫∫ (∫ g† ψ^{a,b}) T_ψ f(a, b) da/a^{m+1} db = ∫ g† f` does not hold for all Schwartz `f`, `g`. -/
theorem not_forall_cliffordWaveletReconstruction_of_ne (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : 0 < C) {C' : ℝ} (hC' : C' ≠ C) :
    ¬ ∀ f g : 𝓢(E, V), C'⁻¹ • ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordWaveletFamily ψ a b x))
          (cliffordWaveletTransform ψ f a b) = ∫ x, cliffordPairingC m (g x) (f x) := by
  intro h
  refine not_forall_cliffordWaveletBracket_eq_of_ne hm hψ hC hC' fun g f => ?_
  have := h f g
  simp_rw [← cliffordDagger_cliffordWaveletTransform] at this
  exact this

/-- **The reproducing property fails with a wrong constant**: for `C > 0` and `C' ≠ C`,
`T_ψ f(a, b) = [K(a, b; ·, ·), T_ψ f]_{C'}` does not hold for all Schwartz `f`, `a > 0`, `b`. -/
theorem not_forall_cliffordWaveletReproducing_of_ne (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : 0 < C) {C' : ℝ} (hC' : C' ≠ C) :
    ¬ ∀ (f : 𝓢(E, V)) (a : ℝ), 0 < a → ∀ b : E, cliffordWaveletTransform ψ f a b =
      cliffordWaveletBracket C' (cliffordWaveletKernelFunction ψ a b) (cliffordWaveletTransform ψ f) := by
  intro h
  have h1 := h ψ 1 one_pos 0
  have h2 := cliffordWaveletTransform_eq_cliffordWaveletBracket_kernel hm hψ hC.ne' ψ one_pos 0
  rw [cliffordWaveletBracket] at h1 h2
  have hT : cliffordWaveletTransform ψ ψ 1 0 = ∫ x, cliffordPairingC m (ψ x) (ψ x) := by
    simp [cliffordWaveletTransform, cliffordWaveletFamily]
  have hX := congrArg (fun v : V => C • v) h2
  simp only [smul_smul, mul_inv_cancel₀ hC.ne', one_smul] at hX
  rw [← hX, smul_smul] at h1
  have h0 : cliffordWaveletTransform ψ ψ 1 0 ∅ ≠ 0 := by
    rw [hT]; exact integral_cliffordPairingC_self_empty_ne_zero (hψ.ne_zero hm hC.ne')
  have h4 := eq_one_of_eq_real_smul_self h0 h1
  have hC'0 : C' ≠ 0 := by rintro rfl; simp at h4
  exact hC' (by field_simp at h4; linarith)

/-! ## Vanishing moments -/

/-- **Vanishing moments filter out polynomials**: if `∫ q ψ = 0` for every real polynomial `q` of
degree `< r`, then `T_ψ[q c](a, b) = 0` for every such `q`, `c ∈ ℂ_m` and `a > 0`. -/
theorem cliffordWaveletTransform_polyBelow_eq_zero {ψ : 𝓢(E, V)} {r : ℕ}
    (hmom : ∀ q ∈ polyBelow m r, ∫ x, q x • ψ x = 0) {q : E → ℝ} (hq : q ∈ polyBelow m r) (c : V)
    {a : ℝ} (ha : 0 < a) (b : E) : cliffordWaveletTransform ψ (fun x => q x • c) a b = 0 := by
  set F : E → V := fun x => cliffordPairingC m (cliffordWaveletFamily ψ a b x) (q x • c)
  have h1 : ∫ x, F x = ∫ x, F (b + x) := (integral_add_left_eq_self F b).symm
  have h2 : ∫ x, F (b + x) = (a ^ m : ℝ) • ∫ y, F (b + a • y) := by
    have := integral_eq_pow_smul_integral_comp_smul volume (fun x => F (b + x)) ha
    rwa [finrank_euclideanSpace_fin] at this
  have h3 : ∀ y, F (b + a • y) = (a ^ (-(m : ℝ) / 2)) •
      cliffordCoordMul (cliffordDagger m (q (b + a • y) • ψ y)) c := fun y => by
    simp only [F, cliffordWaveletFamily, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [cliffordPairingC_apply, map_smul, map_smul, cliffordCoordMul_real_smul_left,
      cliffordCoordMul_real_smul_right, cliffordCoordMul_real_smul_left, smul_smul]
  have hI : Integrable fun y => cliffordDagger m (q (b + a • y) • ψ y) :=
    (cliffordDaggerCLE m).toContinuousLinearMap.integrable_comp
      (integrable_smul_of_mem_polyBelow (comp_affine_mem_polyBelow a b hq) ψ)
  have h4 : ∫ y, cliffordCoordMul (cliffordDagger m (q (b + a • y) • ψ y)) c =
      cliffordCoordMul (cliffordDagger m (∫ y, q (b + a • y) • ψ y)) c := by
    rw [cliffordDagger_integral]
    have := ((cliffordCoordMulL m).flip c).integral_comp_comm hI
    simpa only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply] using this
  rw [cliffordWaveletTransform, show (∫ x, cliffordPairingC m (cliffordWaveletFamily ψ a b x) (q x • c)) = ∫ x, F x
    from rfl, h1, h2]
  simp_rw [h3]
  rw [integral_smul, h4, hmom _ (comp_affine_mem_polyBelow a b hq), map_zero]
  simp [cliffordCoordMul]

/-! ## The Parseval chain in the source's Fourier transform -/

section Chain

local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- The kernel `a⁻¹ |ψ̂(a R⁻¹ ξ)|²` in the source's Fourier transform. -/
def cliffordHatSpinKernel (ψ : E → V) (R : SpecialOrthogonal m) (a : ℝ) (ξ : E) : ℝ :=
  a⁻¹ * ‖cliffordHat ψ (a • (rotationAct R).symm ξ)‖ ^ 2

theorem measurable_cliffordHatSpinKernel (ψ : 𝓢(E, V)) :
    Measurable fun p : (SpecialOrthogonal m × ℝ) × E => cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2 := by
  have h0 : Continuous fun p : (SpecialOrthogonal m × ℝ) × E => (p.1.1, p.2) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have h1 := continuous_rotationAct_symm.comp h0
  have h2 := (continuous_snd.comp continuous_fst).smul h1
  have h3 : Measurable fun p : (SpecialOrthogonal m × ℝ) × E => (p.1.2)⁻¹ := (measurable_snd.comp measurable_fst).inv
  have h4 : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ‖cliffordHat ψ (p.1.2 • (rotationAct p.1.1).symm p.2)‖ ^ 2 :=
    (((continuous_cliffordHat ψ).comp h2).norm.pow 2).measurable
  exact h3.mul h4

/-- `∫_{SO(m)} ∫₀^∞ a⁻¹ |ψ̂(a R⁻¹ ξ)|² da dR = C_ψ`, `ξ ≠ 0`, `m ≥ 2`, `|ψ̂|²/|u|ᵐ` integrable. -/
theorem integral_cliffordHatSpinKernel (hm : 2 ≤ m) (ψ : 𝓢(E, V))
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) {ξ : E} (hξ : ξ ≠ 0) :
    Integrable (fun q : SpecialOrthogonal m × ℝ => cliffordHatSpinKernel ψ q.1 q.2 ξ) (rotationScaleMeasure m) ∧
      ∫ q, cliffordHatSpinKernel ψ q.1 q.2 ξ ∂rotationScaleMeasure m = cliffordSpinAdmissibility m ψ := by
  have hkm : Measurable fun q : SpecialOrthogonal m × ℝ => cliffordHatSpinKernel ψ q.1 q.2 ξ :=
    (measurable_cliffordHatSpinKernel ψ).comp (measurable_id.prodMk measurable_const)
  have hh : Measurable fun u : E => ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((continuous_cliffordHat ψ).norm.pow 2).measurable
  have hL : ∫⁻ q, ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 q.2 ξ) ∂rotationScaleMeasure m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ) := by
    rw [lintegral_prod (fun q : SpecialOrthogonal m × ℝ => ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 q.2 ξ))
      (ENNReal.measurable_ofReal.comp hkm).aemeasurable]
    have hl : ∀ R : SpecialOrthogonal m, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) =
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * ENNReal.ofReal (‖cliffordHat ψ (a • (rotationAct R).symm ξ)‖ ^ 2) :=
      fun R => setLIntegral_congr_fun measurableSet_Ioi fun a ha => ENNReal.ofReal_mul (inv_nonneg.2 (le_of_lt ha))
    simp_rw [hl]
    rw [lintegral_rotationHaar_Ioi hm hh hξ, cliffordSpinAdmissibility_eq_cliffordHat,
      ofReal_integral_eq_lintegral_ofReal hii (Filter.Eventually.of_forall fun u => by positivity)]
    exact lintegral_congr fun u => by rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  have hnn : ∀ᵐ q ∂rotationScaleMeasure m, 0 ≤ cliffordHatSpinKernel ψ q.1 q.2 ξ :=
    ae_rotationScaleMeasure_pos.mono fun q hq => mul_nonneg (inv_nonneg.2 hq.le) (by positivity)
  have hI : Integrable (fun q : SpecialOrthogonal m × ℝ => cliffordHatSpinKernel ψ q.1 q.2 ξ) (rotationScaleMeasure m) := by
    refine ⟨hkm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (hnn.mono fun q hq => Real.eNorm_eq_ofReal hq), hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hkm.aestronglyMeasurable, hL,
    ENNReal.toReal_ofReal (cliffordSpinAdmissibility_nonneg ψ)]

/-- **The admissibility constant as a Clifford-valued integral** [BS01, §4], p. 10, [BDeSS03b, (2)]:
under (i), for `ξ ≠ 0` and `m ≥ 2`,
`∫_{Spin(m)} ∫₀^∞ s ψ̂(a s̄ξs) ψ̂(a s̄ξs)‾ s̄ da/a ds = C_ψ`. -/
theorem integral_cliffordSpinConj_cliffordHat_mul_dagger (hm : 2 ≤ m) (ψ : 𝓢(E, V))
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) {ξ : E} (hξ : ξ ≠ 0) :
    ∫ s, (∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
        (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • cliffordC m 1 := by
  have hpt : ∀ (s : Spin) (a : ℝ), a⁻¹ • cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
      (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ)))) =
        cliffordHatSpinKernel ψ (spinRotation s) a ξ • cliffordC m 1 := fun s a => by
    rw [cliffordSpinConj_cliffordHat_mul_dagger hi, Complex.coe_smul, smul_smul, cliffordHatSpinKernel,
      rotationAct_spinRotation_eq_spinSandwich]
  simp_rw [hpt, integral_smul_const]
  have hI := integral_cliffordHatSpinKernel hm ψ hii hξ
  have hG : AEStronglyMeasurable (fun R : SpecialOrthogonal m => ∫ a in Ioi (0 : ℝ), cliffordHatSpinKernel ψ R a ξ)
      (rotationHaar m) := hI.1.aestronglyMeasurable.integral_prod_right'
  rw [integral_spinHaar_comp hG, ← integral_prod (fun q : SpecialOrthogonal m × ℝ => cliffordHatSpinKernel ψ q.1 q.2 ξ)
    hI.1, show (rotationHaar m).prod (volume.restrict (Ioi (0 : ℝ))) = rotationScaleMeasure m from rfl, hI.2]

end Chain

section Chain2

local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BDeSS03b, (2)]**: `[F_ψ, G_ψ] = (C_ψ (2π)ᵐ)^{−1} ∫ f̂(ξ)‾ (∫_{Spin(m)} ∫₀^∞ s ψ̂(a s̄ξs) ψ̂(a s̄ξs)‾ s̄
da/a ds) ĝ(ξ) dξ`, under (i) and (ii), `m ≥ 2`, `C_ψ ≠ 0`. -/
theorem cliffordSpinWaveletBracket_eq_integral_cliffordHat (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0)
    (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
        (cliffordSpinWaveletTransform ψ g) =
      ((cliffordSpinAdmissibility m ψ * (2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordHat f ξ)
        (cliffordCoordMul (∫ s, (∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordSpinConj s
          (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
            (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) ∂spinHaar m) (cliffordHat g ξ)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hψ := cliffordSpinAdmissible_of_cliffordHat ψ hi hii
  rw [cliffordSpinWaveletBracket_eq hm hψ hC f g, ← integral_cliffordPairingC_cliffordHat f g]
  have h : ∀ᵐ ξ : E, cliffordPairingC m (cliffordHat f ξ)
      (cliffordCoordMul (∫ s, (∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordSpinConj s
        (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
          (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) ∂spinHaar m) (cliffordHat g ξ)) =
        cliffordSpinAdmissibility m ψ • cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ) := by
    filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
    rw [integral_cliffordSpinConj_cliffordHat_mul_dagger hm ψ hi hii hξ, ← Complex.coe_smul,
      cliffordCoordMul_real_smul_one, ContinuousLinearMap.map_smul_of_tower]
  rw [integral_congr_ae h, integral_smul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hC, mul_one]

end Chain2

section Chain3

local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **The second line of the Parseval chain** [BS01, §4], p. 10, corrected: under (i) and (ii),
`m ≥ 2`, `∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ f̂(ξ)‾ s ψ̂(a s̄ξs) ψ̂(a s̄ξs)‾ s̄ ĝ(ξ) da/a dξ ds = C_ψ ∫ f̂‾ ĝ`. -/
theorem integral_cliffordSpinConj_cliffordHat_pairing (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (f g : 𝓢(E, V)) :
    ∫ s, (∫ ξ, ∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordPairingC m (cliffordHat f ξ)
        (cliffordCoordMul (cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
          (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) (cliffordHat g ξ))) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • ∫ ξ, cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set P : E → V := fun ξ => cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ)
  have hPc : Continuous P :=
    Continuous.comp (g := fun p : V × V => cliffordPairingC m p.1 p.2) (f := fun ξ => (cliffordHat f ξ, cliffordHat g ξ))
      continuous_cliffordPairingC ((continuous_cliffordHat f).prodMk (continuous_cliffordHat g))
  have hPi : Integrable P := by
    have h1 : P = fun ξ => cliffordPairingC m (𝓕 f ((2 * π)⁻¹ • ξ)) (𝓕 g ((2 * π)⁻¹ • ξ)) := funext fun ξ => by
      simp only [P, fourier_eq_cliffordHat, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]
    rw [h1]
    exact (integrable_cliffordPairingC_schwartz (𝓕 f) (𝓕 g)).comp_smul (inv_ne_zero (by positivity))
  set H : SpecialOrthogonal m → E → ℝ := fun R ξ => ∫ a in Ioi (0 : ℝ), cliffordHatSpinKernel ψ R a ξ
  have hpt : ∀ (s : Spin) (ξ : E), ∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordPairingC m (cliffordHat f ξ)
      (cliffordCoordMul (cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
        (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) (cliffordHat g ξ)) =
          H (spinRotation s) ξ • P ξ := fun s ξ => by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    rw [cliffordSpinConj_cliffordHat_mul_dagger hi, cliffordCoordMul_real_smul_one,
      ContinuousLinearMap.map_smul_of_tower, smul_smul]
    rfl
  simp_rw [hpt]
  have hk := measurable_cliffordHatSpinKernel ψ
  have hkm : Measurable fun p : (SpecialOrthogonal m × E) × ℝ => cliffordHatSpinKernel ψ p.1.1 p.2 p.1.2 :=
    hk.comp ((measurable_fst.comp measurable_fst |>.prodMk measurable_snd) |>.prodMk (measurable_snd.comp measurable_fst))
  have hHm : StronglyMeasurable fun q : SpecialOrthogonal m × E => H q.1 q.2 :=
    hkm.stronglyMeasurable.integral_prod_right'
  have hQ : Integrable (fun q : SpecialOrthogonal m × E => H q.1 q.2 • P q.2) ((rotationHaar m).prod volume) := by
    refine ⟨(hHm.smul (hPc.comp continuous_snd).stronglyMeasurable).aestronglyMeasurable, ?_⟩
    have hle : ∀ q : SpecialOrthogonal m × E, ‖H q.1 q.2 • P q.2‖ₑ ≤
        (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 a q.2)) * ‖P q.2‖ₑ := fun q => by
      rw [eNorm_smul]
      gcongr
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      exact setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
        Real.eNorm_eq_ofReal (mul_nonneg (inv_nonneg.2 (le_of_lt ha)) (by positivity))
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    have hF : Measurable fun q : SpecialOrthogonal m × E =>
        (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 a q.2)) * ‖P q.2‖ₑ :=
      (ENNReal.measurable_ofReal.comp hkm).lintegral_prod_right'.mul (hPc.comp continuous_snd).eNorm.measurable
    rw [lintegral_prod _ hF.aemeasurable, lintegral_lintegral_swap
      (f := fun (R : SpecialOrthogonal m) (ξ : E) =>
        (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ)) * ‖P ξ‖ₑ) hF.aemeasurable]
    have hξ : ∀ᵐ ξ : E, ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ)) * ‖P ξ‖ₑ
        ∂rotationHaar m = ENNReal.ofReal (cliffordSpinAdmissibility m ψ) * ‖P ξ‖ₑ := by
      filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
      have h1 := (integral_cliffordHatSpinKernel hm ψ hii hξ)
      have hM : Measurable fun R : SpecialOrthogonal m =>
          ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) := by
        have h3 : Measurable fun q : SpecialOrthogonal m × ℝ => ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 q.2 ξ) :=
          ENNReal.measurable_ofReal.comp (hk.comp (measurable_id.prodMk measurable_const))
        exact h3.lintegral_prod_right'
      rw [lintegral_mul_const _ hM]
      congr 1
      rw [← lintegral_prod (fun q : SpecialOrthogonal m × ℝ => ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 q.2 ξ))
        (ENNReal.measurable_ofReal.comp (hk.comp (measurable_id.prodMk measurable_const))).aemeasurable,
        ← h1.2, ofReal_integral_eq_lintegral_ofReal h1.1
          (ae_rotationScaleMeasure_pos.mono fun q hq => mul_nonneg (inv_nonneg.2 hq.le) (by positivity))]
    rw [lintegral_congr_ae hξ, lintegral_const_mul _ (hPc.eNorm.measurable)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPi.2
  have hG : AEStronglyMeasurable (fun R : SpecialOrthogonal m => ∫ ξ, H R ξ • P ξ) (rotationHaar m) :=
    hQ.aestronglyMeasurable.integral_prod_right'
  rw [integral_spinHaar_comp hG, integral_integral_swap (f := fun R ξ => H R ξ • P ξ) hQ, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
  have h1 := integral_cliffordHatSpinKernel hm ψ hii hξ
  rw [integral_smul_const, show (∫ R, H R ξ ∂rotationHaar m) = cliffordSpinAdmissibility m ψ by
    rw [← h1.2, integral_prod (fun q : SpecialOrthogonal m × ℝ => cliffordHatSpinKernel ψ q.1 q.2 ξ) h1.1]]

/-- **The second line of the Parseval chain as printed is false** [BS01, §4], p. 10: with
`(C_ψ (2π)^{2m})^{−1}` it is `(2π)^{−m} ⟨f, g⟩`, not `[F_ψ, G_ψ] = ⟨f, g⟩` (for `ψ ≠ 0`, `m ≥ 2`). -/
theorem not_forall_cliffordSpinWaveletBracket_eq_printed (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0) :
    ¬ ∀ f g : 𝓢(E, V), cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
        (cliffordSpinWaveletTransform ψ g) =
      ((cliffordSpinAdmissibility m ψ * (2 * π) ^ (2 * m))⁻¹ : ℝ) • ∫ s, (∫ ξ, ∫ a in Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m (cliffordHat f ξ)
          (cliffordCoordMul (cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
            (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) (cliffordHat g ξ))) ∂spinHaar m := by
  intro h
  have hψ := cliffordSpinAdmissible_of_cliffordHat ψ hi hii
  have hf : ψ ≠ 0 := by
    rintro rfl
    exact hC (by simp [cliffordSpinAdmissibility])
  have hP : ∫ ξ, cliffordPairingC m (cliffordHat ψ ξ) (cliffordHat ψ ξ) =
      ((2 * π) ^ m : ℝ) • ∫ x, cliffordPairingC m (ψ x) (ψ x) := by
    rw [← integral_cliffordPairingC_cliffordHat ψ ψ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have h1 := h ψ ψ
  rw [cliffordSpinWaveletBracket_eq hm hψ hC ψ ψ, integral_cliffordSpinConj_cliffordHat_pairing hm hi hii ψ ψ, hP,
    smul_smul, smul_smul] at h1
  have h3 := eq_one_of_eq_real_smul_self (integral_cliffordPairingC_self_empty_ne_zero hf) h1
  have h4 : (cliffordSpinAdmissibility m ψ * (2 * π) ^ (2 * m))⁻¹ * cliffordSpinAdmissibility m ψ * (2 * π) ^ m =
      ((2 * π) ^ m)⁻¹ := by
    have h5 : (0 : ℝ) < (2 * π) ^ m := by positivity
    rw [pow_mul', sq]
    field_simp
  rw [h4] at h3
  have h6 : 1 < (2 * π) ^ m := one_lt_pow₀ (by linarith [Real.pi_gt_three]) (by omega)
  have h7 : ((2 * π) ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h6
  linarith

end Chain3

/-- `C/π ≠ C` for `C > 0`. -/
theorem div_ne_self_of_pi {C : ℝ} (hC : 0 < C) : C / π ≠ C := by
  intro h
  have h1 : C = C * π := by rw [div_eq_iff Real.pi_ne_zero] at h; exact h
  have h2 : π = 1 := by nlinarith [Real.pi_gt_three]
  linarith [Real.pi_gt_three]

/-- `2C ≠ C` for `C > 0`. -/
theorem two_mul_ne_self {C : ℝ} (hC : 0 < C) : 2 * C ≠ C := by
  intro h; linarith

end CliffordAnalysis
