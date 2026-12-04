/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.ComplexCliffordProduct
public import ClassicalAnalysis.Fourier.UnitaryFourier
public import ClassicalAnalysis.Fourier.HaarScaling
public import Mathlib.Analysis.Fourier.Convolution

/-!
# The continuous wavelet transform of `ℂ_m`-valued signals

The continuous wavelet transform of [BS00, §2.5] for an arbitrary mother wavelet: for
`ψ ∈ 𝓢(ℝᵐ; ℂ_m)` (`ℂ_m` in the coordinates `CliffordCoordVec m`), the dilated translates
`ψ^{a,b}(x) = a^{−m/2} ψ((x − b)/a)`, `a > 0`, `b ∈ ℝᵐ`, and

`T_ψ f(a, b) = ∫ (ψ^{a,b}(x))† f(x) dx`,

`λ ↦ λ†` the Hermitian conjugation of `ℂ_m` (`ē_j = −e_j`, `ī = −i`), the product that of `ℂ_m`.

## Admissibility

`ψ` is admissible with constant `C` (`CliffordWaveletAdmissible ψ C`) when, with mathlib's
`𝓕ψ(ξ) = ∫ e^{−2πi⟨x, ξ⟩} ψ(x) dx`,

`∫₀^∞ 𝓕ψ(aξ) (𝓕ψ(aξ))† da/a = C`   for every `ξ ≠ 0`,

and `∫₀^∞ |𝓕ψ(aξ)|² da/a` is finite and bounded in `ξ ≠ 0`.  The `a`-integral is invariant under
`a ↦ ca`, so the same condition holds for the source's Fourier transform `ψ̂(u) = 𝓕ψ(u/2π)`.  For a
mother wavelet whose `𝓕ψ (𝓕ψ)†` is real and radial this is the classical condition
`C = A_m^{−1} ∫ |ψ̂(ξ)|²/|ξ|ᵐ dξ < ∞`; a scalar `C` is what lets the noncommutative pairing pass
through the Parseval formula.

## Main results

* `cliffordWaveletTransform_eq_convolution` — in `b`, `T_ψ f(a, ·) = a^{−m/2} Φ_a ⋆ f` for the kernel
  `Φ_a(t) = ψ(−t/a)†` (`cliffordWaveletKernel`), the convolution that of the product of `ℂ_m`;
* `fourier_cliffordWaveletKernel` — `𝓕Φ_a(ξ) = aᵐ (𝓕ψ(aξ))†`;
* `integral_cliffordPairingC_cliffordWaveletTransform` — Plancherel in `b`:
  `∫ (T_ψ f)† T_ψ g db = aᵐ ∫ (𝓕f)† 𝓕ψ(aξ) (𝓕ψ(aξ))† 𝓕g dξ`;
* `integral_cliffordWaveletTransform_pairing` — **the Parseval formula**
  `∫₀^∞ (∫ (T_ψ f(a, b))† T_ψ g(a, b) db) da/a^{m+1} = C ∫ f† g` for Schwartz signals, with the full
  `ℂ_m`-valued pairing.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Module
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-! ## The pairing `(λ, μ) ↦ λ†μ` -/

variable (m) in
/-- The Hermitian conjugation `λ ↦ λ†` of `ℂ_m` as a conjugate-linear continuous map. -/
def cliffordDaggerSL : CliffordCoordVec m →L⋆[ℂ] CliffordCoordVec m :=
  { toFun := cliffordDagger m
    map_add' := map_add _
    map_smul' := cliffordDagger_smul
    cont := (cliffordDagger m).continuous }

theorem cliffordDaggerSL_apply (x : CliffordCoordVec m) : cliffordDaggerSL m x = cliffordDagger m x := rfl

variable (m) in
/-- **The pairing `(λ, μ) ↦ λ†μ`** of `ℂ_m`, a continuous sesquilinear map. -/
def cliffordPairingC : CliffordCoordVec m →L⋆[ℂ] CliffordCoordVec m →L[ℂ] CliffordCoordVec m :=
  (cliffordCoordMulL m).comp (cliffordDaggerSL m)

theorem cliffordPairingC_apply (x y : CliffordCoordVec m) :
    cliffordPairingC m x y = cliffordCoordMul (cliffordDagger m x) y := rfl

/-- `(z λ)† μ = z̄ λ†μ`. -/
theorem cliffordPairingC_smul_left (z : ℂ) (u v : CliffordCoordVec m) :
    cliffordPairingC m (z • u) v = (starRingEnd ℂ z) • cliffordPairingC m u v := by
  rw [ContinuousLinearMap.map_smulₛₗ, smul_apply]

/-- `(λx)†(λy) = x† (λ†λ) y`. -/
theorem cliffordPairingC_mul_mul (c x y : CliffordCoordVec m) :
    cliffordPairingC m (cliffordCoordMul c x) (cliffordCoordMul c y) =
      cliffordPairingC m x (cliffordCoordMul (cliffordCoordMul (cliffordDagger m c) c) y) := by
  simp only [cliffordPairingC_apply, cliffordDagger_mul, cliffordCoordMul_assoc]

/-- `(r x)†(s y) = r s x†y` for real `r`, `s`. -/
theorem cliffordPairingC_real_smul (r s : ℝ) (x y : CliffordCoordVec m) :
    cliffordPairingC m (r • x) (s • y) = (r * s) • cliffordPairingC m x y := by
  rw [cliffordPairingC_apply, cliffordPairingC_apply, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul,
    cliffordDagger_smul, Complex.conj_ofReal, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul,
    Complex.ofReal_mul]

theorem cliffordCoordMul_real_smul_left (r : ℝ) (x y : CliffordCoordVec m) :
    cliffordCoordMul (r • x) y = r • cliffordCoordMul x y := by
  rw [← Complex.coe_smul, cliffordCoordMul_smul_left, Complex.coe_smul]

theorem cliffordCoordMul_real_smul_right (r : ℝ) (x y : CliffordCoordVec m) :
    cliffordCoordMul x (r • y) = r • cliffordCoordMul x y := by
  rw [← Complex.coe_smul, cliffordCoordMul_smul_right, Complex.coe_smul]

/-- `1 μ = μ` in `ℂ_m`. -/
theorem cliffordCoordMul_cliffordC_one_left (y : CliffordCoordVec m) :
    cliffordCoordMul (cliffordC m 1) y = y := by
  rw [cliffordCoordMul_cliffordC_left, cliffordMulC_one, ContinuousLinearMap.id_apply]

/-! ## The wavelets and the transform -/

/-- **The dilated translates** `ψ^{a,b}(x) = a^{−m/2} ψ((x − b)/a)` of a mother wavelet `ψ`. -/
def cliffordWaveletFamily (ψ : E → V) (a : ℝ) (b x : E) : V :=
  (a ^ (-(m : ℝ) / 2)) • ψ (a⁻¹ • (x - b))

/-- **The continuous wavelet transform** `T_ψ f(a, b) = ∫ (ψ^{a,b}(x))† f(x) dx`. -/
def cliffordWaveletTransform (ψ f : E → V) (a : ℝ) (b : E) : V :=
  ∫ x, cliffordPairingC m (cliffordWaveletFamily ψ a b x) (f x)

/-- `T_ψ[z φ] = z T_ψ φ` for a constant `z ∈ ℂ`. -/
theorem cliffordWaveletTransform_const_smul (ψ φ : E → V) (z : ℂ) (a : ℝ) (b : E) :
    cliffordWaveletTransform ψ (fun x => z • φ x) a b = z • cliffordWaveletTransform ψ φ a b := by
  rw [cliffordWaveletTransform, cliffordWaveletTransform, ← integral_smul]
  simp only [map_smul]

/-- **The kernel** `Φ_a(t) = ψ(−t/a)†` of the transform in `b`. -/
def cliffordWaveletKernel (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) : 𝓢(E, V) :=
  postcompCLM (𝕜 := ℝ) (cliffordDagger m)
    (schwartzDilation E V (-a⁻¹) (neg_ne_zero.2 (inv_ne_zero ha.ne')) ψ)

theorem cliffordWaveletKernel_apply (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (t : E) :
    cliffordWaveletKernel ψ ha t = cliffordDagger m (ψ ((-a⁻¹) • t)) := rfl

/-- **The transform in `b` is a convolution**: `T_ψ f(a, b) = a^{−m/2} (Φ_a ⋆ f)(b)`. -/
theorem cliffordWaveletTransform_eq_convolution (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ f a b =
      (a ^ (-(m : ℝ) / 2)) • SchwartzMap.convolution (cliffordCoordMulL m)
        (cliffordWaveletKernel ψ ha) f b := by
  rw [cliffordWaveletTransform, SchwartzMap.convolution_apply, MeasureTheory.convolution_def,
    ← integral_smul]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [cliffordWaveletFamily, cliffordWaveletKernel_apply, sub_sub_cancel, cliffordPairingC_apply,
    ← Complex.coe_smul, cliffordDagger_smul, Complex.conj_ofReal, cliffordCoordMul_smul_left,
    cliffordCoordMulL_apply, Complex.coe_smul]
  congr 4
  rw [neg_smul, ← smul_neg, neg_sub]

variable (m) in
/-- The Hermitian conjugation as a real continuous linear equivalence (an involution). -/
def cliffordDaggerCLE : CliffordCoordVec m ≃L[ℝ] CliffordCoordVec m :=
  { cliffordDagger m with
    invFun := cliffordDagger m
    left_inv := cliffordDagger_cliffordDagger
    right_inv := cliffordDagger_cliffordDagger
    continuous_toFun := (cliffordDagger m).continuous
    continuous_invFun := (cliffordDagger m).continuous }

theorem cliffordDaggerCLE_apply (x : CliffordCoordVec m) : cliffordDaggerCLE m x = cliffordDagger m x := rfl

/-- `(∫ F)† = ∫ F†`, with no integrability hypothesis. -/
theorem cliffordDagger_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (F : X → V) :
    cliffordDagger m (∫ x, F x ∂μ) = ∫ x, cliffordDagger m (F x) ∂μ :=
  ((cliffordDaggerCLE m).integral_comp_comm F).symm

/-- `(z v)† = z̄ v†` for `z` on the unit circle. -/
theorem cliffordDagger_circle_smul (z : Circle) (v : V) :
    cliffordDagger m (z • v) = z⁻¹ • cliffordDagger m v := by
  rw [Circle.smul_def, Circle.smul_def, cliffordDagger_smul, Circle.coe_inv_eq_conj]

/-- **`𝓕Φ_a(ξ) = aᵐ (𝓕ψ(aξ))†`**. -/
theorem fourier_cliffordWaveletKernel (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (ξ : E) :
    𝓕 (cliffordWaveletKernel ψ ha) ξ = (a ^ m : ℝ) • cliffordDagger m (𝓕 ψ (a • ξ)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h := Measure.integral_comp_smul volume
    (fun t : E => Real.fourierChar (⟪t, ξ⟫) • ψ ((-a⁻¹) • t)) (-a)
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_of_pos ha] at h
  have h2 : ∫ t : E, Real.fourierChar (⟪t, ξ⟫) • ψ ((-a⁻¹) • t) =
      (a ^ m) • ∫ s : E, Real.fourierChar (-⟪s, a • ξ⟫) • ψ s := by
    rw [← inv_inv (a ^ m), ← inv_smul_eq_iff₀ (inv_ne_zero (by positivity)), inv_inv, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ ha.ne', one_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    congr 2
    ring
  calc ∫ t : E, Real.fourierChar (-⟪t, ξ⟫) • cliffordWaveletKernel ψ ha t
      = ∫ t : E, cliffordDagger m (Real.fourierChar (⟪t, ξ⟫) • ψ ((-a⁻¹) • t)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [cliffordDagger_circle_smul, cliffordWaveletKernel_apply, ← AddChar.map_neg_eq_inv]
    _ = _ := by
        rw [← cliffordDagger_integral, h2, map_smul]

/-- **Plancherel in `b`**: for fixed `a > 0`,
`∫ (T_ψ f(a, b))† T_ψ g(a, b) db = aᵐ ∫ (𝓕f)† 𝓕ψ(aξ) (𝓕ψ(aξ))† 𝓕g dξ`. -/
theorem integral_cliffordPairingC_cliffordWaveletTransform (ψ f g : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) :
    ∫ b, cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ g a b) =
      (a ^ m : ℝ) • ∫ ξ, cliffordPairingC m (𝓕 f ξ)
        (cliffordCoordMul (cliffordCoordMul (𝓕 ψ (a • ξ)) (cliffordDagger m (𝓕 ψ (a • ξ)))) (𝓕 g ξ)) := by
  have hs : a ^ (-(m : ℝ) / 2) * a ^ (-(m : ℝ) / 2) = (a ^ m)⁻¹ := by
    rw [← Real.rpow_add ha, show -(m : ℝ) / 2 + -(m : ℝ) / 2 = -((m : ℕ) : ℝ) by ring, Real.rpow_neg ha.le,
      Real.rpow_natCast]
  have hpt : ∀ b, cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ g a b) =
      ((a ^ m)⁻¹ : ℝ) • cliffordPairingC m
        (SchwartzMap.convolution (cliffordCoordMulL m) (cliffordWaveletKernel ψ ha) f b)
        (SchwartzMap.convolution (cliffordCoordMulL m) (cliffordWaveletKernel ψ ha) g b) := fun b => by
    rw [cliffordWaveletTransform_eq_convolution ψ f ha, cliffordWaveletTransform_eq_convolution ψ g ha,
      cliffordPairingC_real_smul, hs]
  simp_rw [hpt]
  rw [integral_smul, ← integral_sesq_fourier_fourier _ _ (cliffordPairingC m)]
  simp only [SchwartzMap.fourier_convolution, pairing_apply_apply, cliffordCoordMulL_apply,
    cliffordPairingC_mul_mul]
  rw [← integral_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_cliffordWaveletKernel ψ ha, map_smul (cliffordDagger m), cliffordDagger_cliffordDagger,
    cliffordCoordMul_real_smul_left, cliffordCoordMul_real_smul_right, smul_smul,
    cliffordCoordMul_real_smul_left, ContinuousLinearMap.map_smul_of_tower, smul_smul]
  congr 1
  field_simp

/-! ## Admissibility and the Parseval formula -/

/-- **Admissibility** of a mother wavelet `ψ` with constant `C`, in mathlib's Fourier transform:
`∫₀^∞ 𝓕ψ(aξ) (𝓕ψ(aξ))† da/a = C` for every `ξ ≠ 0`, the integrals `∫₀^∞ |𝓕ψ(aξ)|² da/a` finite and
bounded in `ξ ≠ 0`. -/
structure CliffordWaveletAdmissible (ψ : 𝓢(E, V)) (C : ℝ) : Prop where
  integral_eq : ∀ ξ : E, ξ ≠ 0 → ∫ a in Set.Ioi (0 : ℝ),
    a⁻¹ • cliffordCoordMul (𝓕 ψ (a • ξ)) (cliffordDagger m (𝓕 ψ (a • ξ))) = C • cliffordC m 1
  integrableOn : ∀ ξ : E, ξ ≠ 0 → IntegrableOn (fun a : ℝ => a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2) (Set.Ioi 0)
  bounded : ∃ D : ℝ, ∀ ξ : E, ξ ≠ 0 → ∫ a in Set.Ioi (0 : ℝ), a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2 ≤ D

/-- `‖x† (c c†) y‖ ≤ 2^{3m} ‖x‖ ‖c‖² ‖y‖`. -/
theorem norm_cliffordPairingC_mul_dagger_le (x c y : V) :
    ‖cliffordPairingC m x (cliffordCoordMul (cliffordCoordMul c (cliffordDagger m c)) y)‖ ≤
      (2 ^ m) ^ 3 * (‖x‖ * ‖c‖ ^ 2 * ‖y‖) := by
  rw [cliffordPairingC_apply]
  refine (norm_cliffordCoordMul_le _ _).trans ?_
  rw [norm_cliffordDagger]
  have h1 := norm_cliffordCoordMul_le (cliffordCoordMul c (cliffordDagger m c)) y
  have h2 := norm_cliffordCoordMul_le c (cliffordDagger m c)
  rw [norm_cliffordDagger] at h2
  have h0 : (0 : ℝ) ≤ 2 ^ m := by positivity
  calc 2 ^ m * ‖x‖ * ‖cliffordCoordMul (cliffordCoordMul c (cliffordDagger m c)) y‖
      ≤ 2 ^ m * ‖x‖ * (2 ^ m * (2 ^ m * ‖c‖ * ‖c‖) * ‖y‖) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

/-- The scale–frequency integrand `a⁻¹ (𝓕f)† 𝓕ψ(aξ) (𝓕ψ(aξ))† 𝓕g`. -/
def cliffordWaveletScaleIntegrand (ψ f g : 𝓢(E, V)) (a : ℝ) (ξ : E) : V :=
  a⁻¹ • cliffordPairingC m (𝓕 f ξ)
    (cliffordCoordMul (cliffordCoordMul (𝓕 ψ (a • ξ)) (cliffordDagger m (𝓕 ψ (a • ξ)))) (𝓕 g ξ))

theorem continuous_cliffordCoordMul_dagger (ψ : 𝓢(E, V)) :
    Continuous fun p : ℝ × E => cliffordCoordMul (𝓕 ψ (p.1 • p.2)) (cliffordDagger m (𝓕 ψ (p.1 • p.2))) := by
  have hc : Continuous fun p : ℝ × E => 𝓕 ψ (p.1 • p.2) :=
    (𝓕 ψ).continuous.comp (continuous_fst.smul continuous_snd)
  simp only [← cliffordCoordMulL_apply]
  exact ((cliffordCoordMulL m).continuous.comp hc).clm_apply ((cliffordDagger m).continuous.comp hc)

theorem continuous_cliffordWaveletScaleIntegrand_mul (ψ f g : 𝓢(E, V)) :
    Continuous fun p : ℝ × E => cliffordPairingC m (𝓕 f p.2)
      (cliffordCoordMul (cliffordCoordMul (𝓕 ψ (p.1 • p.2)) (cliffordDagger m (𝓕 ψ (p.1 • p.2)))) (𝓕 g p.2)) := by
  have h := continuous_cliffordCoordMul_dagger ψ
  simp only [← cliffordCoordMulL_apply] at h ⊢
  exact ((cliffordPairingC m).continuous.comp ((𝓕 f).continuous.comp continuous_snd)).clm_apply
    (((cliffordCoordMulL m).continuous.comp h).clm_apply ((𝓕 g).continuous.comp continuous_snd))

/-- `‖a⁻¹ (𝓕f)† 𝓕ψ(aξ) (𝓕ψ(aξ))† 𝓕g‖ ≤ 2^{3m} ‖𝓕f‖ ‖𝓕g‖ a⁻¹ |𝓕ψ(aξ)|²` for `a > 0`. -/
theorem norm_cliffordWaveletScaleIntegrand_le (ψ f g : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (ξ : E) :
    ‖cliffordWaveletScaleIntegrand ψ f g a ξ‖ ≤
      (2 ^ m) ^ 3 * ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ * (a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2) := by
  rw [cliffordWaveletScaleIntegrand, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
  have h := norm_cliffordPairingC_mul_dagger_le (𝓕 f ξ) (𝓕 ψ (a • ξ)) (𝓕 g ξ)
  calc a⁻¹ * _ ≤ a⁻¹ * ((2 ^ m) ^ 3 * (‖𝓕 f ξ‖ * ‖𝓕 ψ (a • ξ)‖ ^ 2 * ‖𝓕 g ξ‖)) := by gcongr
    _ = _ := by ring

theorem aestronglyMeasurable_cliffordWaveletScaleIntegrand (ψ f g : 𝓢(E, V)) :
    AEStronglyMeasurable (Function.uncurry (cliffordWaveletScaleIntegrand ψ f g))
      ((volume.restrict (Set.Ioi 0)).prod volume) :=
  ((measurable_inv.comp measurable_fst).smul
    (continuous_cliffordWaveletScaleIntegrand_mul ψ f g).measurable).aestronglyMeasurable

/-- The scale–frequency integrand is integrable on `(0, ∞) × ℝᵐ`. -/
theorem integrable_cliffordWaveletScaleIntegrand (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f g : 𝓢(E, V)) :
    Integrable (Function.uncurry (cliffordWaveletScaleIntegrand ψ f g))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨D, hD⟩ := hψ.bounded
  set K : ℝ := (2 ^ m) ^ 3
  have hK : 0 ≤ K := by positivity
  have hmeas := aestronglyMeasurable_cliffordWaveletScaleIntegrand ψ f g
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
    refine Integrable.mono' (((hψ.integrableOn ξ hξ).const_mul (K * ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖))) ?_ ?_
    · exact ((measurable_inv.smul ((continuous_cliffordWaveletScaleIntegrand_mul ψ f g).comp
        (continuous_id.prodMk continuous_const)).measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact norm_cliffordWaveletScaleIntegrand_le ψ f g ha ξ
  · have hb : ∀ᵐ ξ : E ∂volume, ‖∫ a in Set.Ioi (0 : ℝ),
        ‖Function.uncurry (cliffordWaveletScaleIntegrand ψ f g) (a, ξ)‖‖ ≤ K * D * (‖𝓕 f ξ‖ * ‖𝓕 g ξ‖) := by
      filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ a in Set.Ioi (0 : ℝ), ‖Function.uncurry (cliffordWaveletScaleIntegrand ψ f g) (a, ξ)‖
          ≤ ∫ a in Set.Ioi (0 : ℝ), K * ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ * (a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2) := by
            refine setIntegral_mono_on ?_ ((hψ.integrableOn ξ hξ).const_mul _) measurableSet_Ioi
              fun a ha => norm_cliffordWaveletScaleIntegrand_le ψ f g ha ξ
            refine Integrable.mono' ((hψ.integrableOn ξ hξ).const_mul (K * ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖)) ?_ ?_
            · exact ((measurable_inv.smul ((continuous_cliffordWaveletScaleIntegrand_mul ψ f g).comp
                (continuous_id.prodMk continuous_const)).measurable)).norm.aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
              rw [norm_norm]
              exact norm_cliffordWaveletScaleIntegrand_le ψ f g ha ξ
        _ = K * ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ * ∫ a in Set.Ioi (0 : ℝ), a⁻¹ * ‖𝓕 ψ (a • ξ)‖ ^ 2 := integral_const_mul _ _
        _ ≤ K * ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ * D := by gcongr; exact hD ξ hξ
        _ = _ := by ring
    have hfg : Integrable (fun ξ : E => K * D * (‖𝓕 f ξ‖ * ‖𝓕 g ξ‖)) := by
      refine Integrable.const_mul ?_ _
      refine ((𝓕 f).integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 (𝓕 g))).mono'
        ((𝓕 f).continuous.norm.mul (𝓕 g).continuous.norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_norm, norm_norm]
      gcongr
      exact SchwartzMap.norm_le_seminorm ℝ _ ξ
    exact hfg.mono' (hmeas.norm.prod_swap.integral_prod_right') hb

/-- `a ↦ a⁻¹ 𝓕ψ(aξ) (𝓕ψ(aξ))†` is integrable on `(0, ∞)` for an admissible `ψ` and `ξ ≠ 0`. -/
theorem integrableOn_cliffordCoordMul_dagger {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    {ξ : E} (hξ : ξ ≠ 0) :
    IntegrableOn (fun a : ℝ => a⁻¹ • cliffordCoordMul (𝓕 ψ (a • ξ)) (cliffordDagger m (𝓕 ψ (a • ξ))))
      (Set.Ioi 0) := by
  refine Integrable.mono' ((hψ.integrableOn ξ hξ).const_mul (2 ^ m)) ?_ ?_
  · exact (measurable_inv.smul ((continuous_cliffordCoordMul_dagger ψ).comp
      (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (show (0 : ℝ) < a from ha))]
    have h := norm_cliffordCoordMul_le (𝓕 ψ (a • ξ)) (cliffordDagger m (𝓕 ψ (a • ξ)))
    rw [norm_cliffordDagger] at h
    have ha0 : (0 : ℝ) ≤ a⁻¹ := inv_nonneg.2 (le_of_lt ha)
    calc a⁻¹ * _ ≤ a⁻¹ * (2 ^ m * ‖𝓕 ψ (a • ξ)‖ * ‖𝓕 ψ (a • ξ)‖) := by
          gcongr
      _ = _ := by ring

/-- `∫₀^∞ a⁻¹ (𝓕f)† 𝓕ψ(aξ) (𝓕ψ(aξ))† 𝓕g da = C (𝓕f)† 𝓕g` for `ξ ≠ 0`. -/
theorem integral_cliffordWaveletScaleIntegrand {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (f g : 𝓢(E, V)) {ξ : E} (hξ : ξ ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), cliffordWaveletScaleIntegrand ψ f g a ξ =
      C • cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ) := by
  set L : V →L[ℂ] V := (cliffordPairingC m (𝓕 f ξ)).comp ((cliffordCoordMulL m).flip (𝓕 g ξ))
  have hL : ∀ a : ℝ, cliffordWaveletScaleIntegrand ψ f g a ξ =
      L (a⁻¹ • cliffordCoordMul (𝓕 ψ (a • ξ)) (cliffordDagger m (𝓕 ψ (a • ξ)))) := fun a => by
    rw [ContinuousLinearMap.map_smul_of_tower]
    rfl
  simp_rw [hL]
  rw [L.integral_comp_comm (integrableOn_cliffordCoordMul_dagger hψ hξ), hψ.integral_eq ξ hξ,
    ContinuousLinearMap.map_smul_of_tower]
  congr 1
  change cliffordPairingC m (𝓕 f ξ) (cliffordCoordMul (cliffordC m 1) (𝓕 g ξ)) = _
  rw [cliffordCoordMul_cliffordC_one_left]

/-- **The Parseval formula of the continuous wavelet transform**: for an admissible `ψ` with
constant `C` and Schwartz signals `f`, `g`,
`∫₀^∞ (∫_{ℝᵐ} (T_ψ f(a, b))† T_ψ g(a, b) db) da/a^{m+1} = C ∫ f† g`. -/
theorem integral_cliffordWaveletTransform_pairing (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f g : 𝓢(E, V)) :
    ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b,
        cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ g a b) =
      C • ∫ x, cliffordPairingC m (f x) (g x) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h1 : ∀ a ∈ Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b,
      cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ g a b) =
        ∫ ξ, cliffordWaveletScaleIntegrand ψ f g a ξ := fun a ha => by
    have ha' : (0 : ℝ) < a := ha
    rw [integral_cliffordPairingC_cliffordWaveletTransform ψ f g ha', smul_smul, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [cliffordWaveletScaleIntegrand]
    congr 1
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1,
    integral_integral_swap (integrable_cliffordWaveletScaleIntegrand hm hψ f g),
    integral_congr_ae (((volume : Measure E).ae_ne 0).mono fun ξ hξ =>
      integral_cliffordWaveletScaleIntegrand hψ f g hξ),
    integral_smul, integral_sesq_fourier_fourier]

/-! ## The Fourier transform of the source and the Fourier forms of the transform -/

/-- **The Fourier transform of the source**, `f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx`. -/
def cliffordHat (f : E → V) (u : E) : V :=
  ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) • f x

/-- **The two Fourier transforms**: `𝓕f(ξ) = f̂(2πξ)`. -/
theorem fourier_eq_cliffordHat (f : 𝓢(E, V)) (ξ : E) : 𝓕 f ξ = cliffordHat f ((2 * π) • ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', cliffordHat]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [real_inner_smul_right]
  congr 1
  push_cast
  ring_nf

/-- **`ψ̂^{a,b}(u) = e^{−i⟨b, u⟩} ψ̂^{a,0}(u) = a^{m/2} e^{−i⟨b, u⟩} ψ̂(a u)`**, `a > 0`, for any `ψ`. -/
theorem cliffordHat_cliffordWaveletFamily (ψ : E → V) {a : ℝ} (ha : 0 < a) (b u : E) :
    cliffordHat (cliffordWaveletFamily ψ a b) u =
        Complex.exp (-(Complex.I * ⟪b, u⟫)) • cliffordHat (cliffordWaveletFamily ψ a 0) u ∧
      cliffordHat (cliffordWaveletFamily ψ a b) u =
        (a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, u⟫)) • cliffordHat ψ (a • u)) := by
  have h1 : ∀ c : E, cliffordHat (cliffordWaveletFamily ψ a c) u =
      Complex.exp (-(Complex.I * ⟪c, u⟫)) •
        ∫ y, Complex.exp (-(Complex.I * ⟪y, u⟫)) • cliffordWaveletFamily ψ a 0 y := fun c => by
    rw [cliffordHat, ← integral_smul, ← integral_add_left_eq_self (μ := (volume : Measure E)) _ c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [cliffordWaveletFamily, smul_smul, inner_add_left, add_sub_cancel_left, sub_zero]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : ∫ y, Complex.exp (-(Complex.I * ⟪y, u⟫)) • cliffordWaveletFamily ψ a 0 y =
      (a ^ ((m : ℝ) / 2)) • cliffordHat ψ (a • u) := by
    have h := Measure.integral_comp_smul volume
      (fun y : E => Complex.exp (-(Complex.I * ⟪y, u⟫)) • cliffordWaveletFamily ψ a 0 y) a
    rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos ha] at h
    have h' : ∫ y, Complex.exp (-(Complex.I * ⟪y, u⟫)) • cliffordWaveletFamily ψ a 0 y =
        (a ^ m) • ∫ x, Complex.exp (-(Complex.I * ⟪a • x, u⟫)) • cliffordWaveletFamily ψ a 0 (a • x) := by
      rw [h, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h', cliffordHat, ← integral_smul, ← integral_smul]
    have hp : a ^ m * a ^ (-(m : ℝ) / 2) = a ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ha]
      congr 1
      ring
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [cliffordWaveletFamily, sub_zero, smul_smul, inv_mul_cancel₀ ha.ne', one_smul,
      real_inner_smul_left, real_inner_smul_right]
    rw [smul_comm (Complex.exp _) (a ^ (-(m : ℝ) / 2)) (ψ z), smul_smul, hp]
  constructor
  · rw [h1 b]
    rfl
  · rw [h1 b, h2, smul_comm]

variable (m) in
/-- **The wavelets `ψ^{a,b}` as Schwartz functions**, `a > 0`. -/
def cliffordWaveletFamilySchwartz (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) : 𝓢(E, V) :=
  (a ^ (-(m : ℝ) / 2)) • compSubConstCLM ℂ b (schwartzDilation E V a⁻¹ (inv_ne_zero ha.ne') ψ)

theorem cliffordWaveletFamilySchwartz_apply (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b x : E) :
    cliffordWaveletFamilySchwartz m ψ ha b x = cliffordWaveletFamily ψ a b x := rfl

/-- **The transform in terms of the Fourier transform**, mathlib's normalization:
`T_ψ f(a, b) = ∫ (𝓕ψ^{a,b})† 𝓕f`. -/
theorem cliffordWaveletTransform_eq_integral_fourier (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ f a b =
      ∫ ξ, cliffordPairingC m (𝓕 (cliffordWaveletFamilySchwartz m ψ ha b) ξ) (𝓕 f ξ) := by
  rw [integral_sesq_fourier_fourier, cliffordWaveletTransform]
  rfl

/-- **The transform in terms of the source's Fourier transform**, the first line:
`T_ψ f(a, b) = (2π)^{−m} ∫ (ψ̂^{a,b}(u))† f̂(u) du`. -/
theorem cliffordWaveletTransform_eq_cliffordHat (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ f a b =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat (cliffordWaveletFamily ψ a b) u)
        (cliffordHat f u) := by
  rw [cliffordWaveletTransform_eq_integral_fourier ψ f ha b]
  conv_rhs => rw [integral_eq_pow_smul_integral_comp_smul volume _ (show (0 : ℝ) < 2 * π by positivity),
    finrank_euclideanSpace_fin, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat]
  rfl

/-- **The transform in terms of the source's Fourier transform**, the second and third lines:
`T_ψ f(a, b) = a^{m/2}/(2π)ᵐ ∫ e^{i⟨b, u⟩} (ψ̂(a u))† f̂(u) du = a^{m/2}/(2π)ᵐ ((ψ̂(a ·))† f̂)^(−b)`. -/
theorem cliffordWaveletTransform_eq_cliffordHat_dilate (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ f a b =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • ∫ u, Complex.exp (Complex.I * ⟪b, u⟫) •
          cliffordCoordMul (cliffordDagger m (cliffordHat ψ (a • u))) (cliffordHat f u) ∧
      cliffordWaveletTransform ψ f a b =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordHat (fun u =>
          cliffordCoordMul (cliffordDagger m (cliffordHat ψ (a • u))) (cliffordHat f u)) (-b) := by
  have h2 : cliffordWaveletTransform ψ f a b =
      ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • ∫ u, Complex.exp (Complex.I * ⟪b, u⟫) •
        cliffordCoordMul (cliffordDagger m (cliffordHat ψ (a • u))) (cliffordHat f u) := by
    rw [cliffordWaveletTransform_eq_cliffordHat ψ f ha b, div_eq_inv_mul, mul_smul,
      ← integral_smul (a ^ ((m : ℝ) / 2))]
    refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    dsimp only
    rw [(cliffordHat_cliffordWaveletFamily ψ ha b u).2, cliffordPairingC_apply, map_smul,
      cliffordDagger_smul, cliffordCoordMul_real_smul_left, cliffordCoordMul_smul_left]
    have he : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ⟪b, u⟫))) = Complex.exp (Complex.I * ⟪b, u⟫) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [he]
  refine ⟨h2, h2.trans ?_⟩
  congr 1
  rw [cliffordHat]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [inner_neg_right, real_inner_comm b u]
  congr 2
  push_cast
  ring

/-! ## The transform in `L²((0, ∞) × ℝᵐ, a^{−(m+1)} da db)` -/

/-- `[λ†λ]₀ = |λ|²`. -/
theorem cliffordPairingC_self_empty (x : V) : cliffordPairingC m x x ∅ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [cliffordPairingC_apply, norm_sq_eq_cliffordDagger_mul_self]

variable (m) in
/-- The scalar coordinate `λ ↦ λ_∅` of `ℂ_m`. -/
def cliffordEmptyCoordL : V →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (∅ : Finset (Fin m))

theorem cliffordEmptyCoordL_apply (x : V) : cliffordEmptyCoordL m x = x ∅ := rfl

theorem continuous_cliffordPairingC : Continuous fun p : V × V => cliffordPairingC m p.1 p.2 :=
  ((cliffordPairingC m).continuous.comp continuous_fst).clm_apply continuous_snd

/-- `‖λ†μ‖ ≤ 2ᵐ ‖λ‖ ‖μ‖`. -/
theorem norm_cliffordPairingC_le (x y : V) : ‖cliffordPairingC m x y‖ ≤ 2 ^ m * ‖x‖ * ‖y‖ := by
  have h := norm_cliffordCoordMul_le (cliffordDagger m x) y
  rw [norm_cliffordDagger] at h
  exact h

/-- The transform is jointly measurable in `(a, b)`, for a measurable signal. -/
theorem stronglyMeasurable_cliffordWaveletTransform (ψ : 𝓢(E, V)) {f : E → V} (hf : Measurable f) :
    StronglyMeasurable fun p : ℝ × E => cliffordWaveletTransform ψ f p.1 p.2 := by
  have hψ := ψ.continuous.measurable
  have h1 : Measurable fun q : (ℝ × E) × E => (q.1.1 ^ (-(m : ℝ) / 2)) • ψ (q.1.1⁻¹ • (q.2 - q.1.2)) := by
    fun_prop
  have h1' : Measurable fun q : (ℝ × E) × E => cliffordWaveletFamily ψ q.1.1 q.1.2 q.2 := h1
  have hm : Measurable fun q : (ℝ × E) × E =>
      cliffordPairingC m (cliffordWaveletFamily ψ q.1.1 q.1.2 q.2) (f q.2) :=
    Measurable.comp (g := fun p : V × V => cliffordPairingC m p.1 p.2)
      (f := fun q : (ℝ × E) × E => (cliffordWaveletFamily ψ q.1.1 q.1.2 q.2, f q.2))
      continuous_cliffordPairingC.measurable (h1'.prodMk (hf.comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'

/-- For `a > 0`, `b ↦ T_ψ f(a, b)` is a Schwartz function. -/
theorem exists_schwartz_cliffordWaveletTransform (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) :
    ∃ F : 𝓢(E, V), ∀ b, cliffordWaveletTransform ψ f a b = F b :=
  ⟨(a ^ (-(m : ℝ) / 2)) • SchwartzMap.convolution (cliffordCoordMulL m) (cliffordWaveletKernel ψ ha) f,
    cliffordWaveletTransform_eq_convolution ψ f ha⟩

/-- For `a > 0`, `b ↦ |T_ψ f(a, b)|²` is integrable. -/
theorem integrable_norm_sq_cliffordWaveletTransform (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) :
    Integrable fun b => ‖cliffordWaveletTransform ψ f a b‖ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_schwartz_cliffordWaveletTransform ψ f ha
  simp_rw [hF]
  exact (F.memLp 2).integrable_norm_pow two_ne_zero

/-- For `a > 0`, `b ↦ (T_ψ f(a, b))† T_ψ g(a, b)` is integrable. -/
theorem integrable_cliffordPairingC_cliffordWaveletTransform (ψ f g : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) :
    Integrable fun b => cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ g a b) := by
  obtain ⟨F, hF⟩ := exists_schwartz_cliffordWaveletTransform ψ f ha
  obtain ⟨G, hG⟩ := exists_schwartz_cliffordWaveletTransform ψ g ha
  simp_rw [hF, hG]
  refine ((F.integrable.norm.const_mul (2 ^ m)).mul_const (SchwartzMap.seminorm ℝ 0 0 G)).mono'
    (continuous_cliffordPairingC.comp (F.continuous.prodMk G.continuous)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun b => ?_)
  refine (norm_cliffordPairingC_le _ _).trans ?_
  gcongr
  exact SchwartzMap.norm_le_seminorm ℝ _ b

/-- The scalar part of the Parseval integrand: `[(T_ψ f)† T_ψ f]₀ = |T_ψ f|²`, integrated. -/
theorem integral_norm_sq_eq_cliffordEmptyCoordL (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) :
    ((∫ b, ‖cliffordWaveletTransform ψ f a b‖ ^ 2 : ℝ) : ℂ) = cliffordEmptyCoordL m
      (∫ b, cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ f a b)) := by
  rw [← (cliffordEmptyCoordL m).integral_comp_comm
    (integrable_cliffordPairingC_cliffordWaveletTransform ψ f f ha), ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  dsimp only
  rw [cliffordEmptyCoordL_apply, cliffordPairingC_self_empty]

/-- For `a > 0`: `a^{−(m+1)} ∫ (T_ψ f)† T_ψ g db = ∫ (scale–frequency integrand)(a, ξ) dξ`. -/
theorem smul_integral_cliffordPairingC_eq_integral_scaleIntegrand (ψ f g : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) :
    ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m (cliffordWaveletTransform ψ f a b)
        (cliffordWaveletTransform ψ g a b) = ∫ ξ, cliffordWaveletScaleIntegrand ψ f g a ξ := by
  rw [integral_cliffordPairingC_cliffordWaveletTransform ψ f g ha, smul_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [cliffordWaveletScaleIntegrand]
  congr 1
  field_simp
  ring

/-- `a ↦ a^{−(m+1)} ∫ |T_ψ f(a, b)|² db` is integrable on `(0, ∞)`. -/
theorem integrableOn_inv_mul_integral_norm_sq_cliffordWaveletTransform (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f : 𝓢(E, V)) :
    IntegrableOn (fun a : ℝ => (a ^ (m + 1))⁻¹ * ∫ b, ‖cliffordWaveletTransform ψ f a b‖ ^ 2) (Set.Ioi 0) := by
  have h := ((integrable_cliffordWaveletScaleIntegrand hm hψ f f).integral_prod_left).norm
  simp only [Function.uncurry_apply_pair] at h
  refine h.mono' ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    exact (measurable_id.pow_const _).inv.mul
      ((stronglyMeasurable_cliffordWaveletTransform ψ f.continuous.measurable).norm.measurable.pow_const
        2).stronglyMeasurable.integral_prod_right'.measurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' : (0 : ℝ) < a := ha
    rw [← smul_integral_cliffordPairingC_eq_integral_scaleIntegrand ψ f f ha', norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (a ^ (m + 1))⁻¹)]
    gcongr
    have := congrArg (fun z : ℂ => ‖z‖) (integral_norm_sq_eq_cliffordEmptyCoordL ψ f ha')
    simp only [Complex.norm_real, Real.norm_eq_abs] at this
    rw [this, cliffordEmptyCoordL_apply]
    exact PiLp.norm_apply_le _ _

/-- **The transform maps into `L²((0, ∞) × ℝᵐ, a^{−(m+1)} da db)`**: for a Schwartz signal,
`(a, b) ↦ a^{−(m+1)} |T_ψ f(a, b)|²` is integrable. -/
theorem integrable_inv_mul_norm_sq_cliffordWaveletTransform (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f : 𝓢(E, V)) :
    Integrable (fun p : ℝ × E => (p.1 ^ (m + 1))⁻¹ * ‖cliffordWaveletTransform ψ f p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × E =>
      (p.1 ^ (m + 1))⁻¹ * ‖cliffordWaveletTransform ψ f p.1 p.2‖ ^ 2) ((volume.restrict (Set.Ioi 0)).prod volume) :=
    ((measurable_fst.pow_const _).inv.mul ((stronglyMeasurable_cliffordWaveletTransform ψ
      f.continuous.measurable).norm.measurable.pow_const 2)).aestronglyMeasurable
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun a ha => ?_
    exact (integrable_norm_sq_cliffordWaveletTransform ψ f ha).const_mul ((a ^ (m + 1))⁻¹)
  · refine (integrableOn_inv_mul_integral_norm_sq_cliffordWaveletTransform hm hψ f).congr_fun (fun a ha => ?_)
      measurableSet_Ioi
    have ha : 0 < a := ha
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- **The isometry**: `∫₀^∞ (∫ |T_ψ f(a, b)|² db) da/a^{m+1} = C ∫ |f|²`. -/
theorem integral_inv_mul_integral_norm_sq_cliffordWaveletTransform (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f : 𝓢(E, V)) :
    ∫ a in Set.Ioi (0 : ℝ), (a ^ (m + 1))⁻¹ * ∫ b, ‖cliffordWaveletTransform ψ f a b‖ ^ 2 =
      C * ∫ x, ‖f x‖ ^ 2 := by
  have h := congrArg (cliffordEmptyCoordL m) (integral_cliffordWaveletTransform_pairing hm hψ f f)
  have hI : Integrable fun x => cliffordPairingC m (f x) (f x) :=
    ((f.integrable.norm.const_mul (2 ^ m)).mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono'
      (continuous_cliffordPairingC.comp (f.continuous.prodMk f.continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (norm_cliffordPairingC_le _ _).trans (by
        gcongr; exact SchwartzMap.norm_le_seminorm ℝ _ x))
  have hR : cliffordEmptyCoordL m (C • ∫ x, cliffordPairingC m (f x) (f x)) = ((C * ∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.map_smul_of_tower, ← (cliffordEmptyCoordL m).integral_comp_comm hI,
      Complex.ofReal_mul, ← integral_complex_ofReal, Complex.real_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [cliffordEmptyCoordL_apply, cliffordPairingC_self_empty]
  have hiL : IntegrableOn (fun a : ℝ => ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b,
      cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ f a b)) (Set.Ioi 0) := by
    have h2 : Integrable (fun a => ∫ ξ, cliffordWaveletScaleIntegrand ψ f f a ξ) (volume.restrict (Set.Ioi 0)) :=
      (integrable_cliffordWaveletScaleIntegrand hm hψ f f).integral_prod_left
    refine IntegrableOn.congr_fun h2 (fun a ha => ?_) measurableSet_Ioi
    exact (smul_integral_cliffordPairingC_eq_integral_scaleIntegrand ψ f f ha).symm
  have hL : cliffordEmptyCoordL m (∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b,
      cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ f a b)) =
        ((∫ a in Set.Ioi (0 : ℝ), (a ^ (m + 1))⁻¹ * ∫ b, ‖cliffordWaveletTransform ψ f a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← (cliffordEmptyCoordL m).integral_comp_comm hiL, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    rw [ContinuousLinearMap.map_smul_of_tower, ← integral_norm_sq_eq_cliffordEmptyCoordL ψ f ha,
      Complex.ofReal_mul, Complex.real_smul]
  rw [hL, hR] at h
  exact_mod_cast h

/-- Almost every `(a, b)` of `(0, ∞) × ℝᵐ` has `a > 0`. -/
theorem ae_pos_fst : ∀ᵐ p ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)), 0 < p.1 := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure E)) (Set.Ioi 0)
    Set.univ
  rw [Measure.restrict_univ] at h
  rw [h]
  exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun p hp => hp.1

/-- `(a, b) ↦ a^{−(m+1)} (T_ψ f(a, b))† T_ψ g(a, b)` is integrable on `(0, ∞) × ℝᵐ` as soon as
`a^{−(m+1)} |T_ψ f|²` and `a^{−(m+1)} |T_ψ g|²` are, for any Schwartz `ψ`. -/
theorem integrable_smul_cliffordPairingC_of_integrable_norm_sq {ψ f g : 𝓢(E, V)}
    (hf : Integrable (fun p : ℝ × E => (p.1 ^ (m + 1))⁻¹ * ‖cliffordWaveletTransform ψ f p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod volume))
    (hg : Integrable (fun p : ℝ × E => (p.1 ^ (m + 1))⁻¹ * ‖cliffordWaveletTransform ψ g p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod volume)) :
    Integrable (fun p : ℝ × E => ((p.1 ^ (m + 1))⁻¹ : ℝ) •
        cliffordPairingC m (cliffordWaveletTransform ψ f p.1 p.2) (cliffordWaveletTransform ψ g p.1 p.2))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have hmF := stronglyMeasurable_cliffordWaveletTransform ψ f.continuous.measurable
  have hmG := stronglyMeasurable_cliffordWaveletTransform ψ g.continuous.measurable
  refine (((hf.add hg).const_mul (2 ^ m))).mono' ?_
    (ae_pos_fst.mono fun p hp => ?_)
  · exact (((measurable_fst.pow_const _).inv.stronglyMeasurable).smul
      (continuous_cliffordPairingC.comp_stronglyMeasurable (hmF.prodMk hmG))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hp.le _))]
    have h1 := norm_cliffordPairingC_le (cliffordWaveletTransform ψ f p.1 p.2) (cliffordWaveletTransform ψ g p.1 p.2)
    have h0 : 0 ≤ (p.1 ^ (m + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hp.le _)
    obtain ⟨x, hx⟩ : ∃ x, x = ‖cliffordWaveletTransform ψ f p.1 p.2‖ := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = ‖cliffordWaveletTransform ψ g p.1 p.2‖ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = (p.1 ^ (m + 1))⁻¹ := ⟨_, rfl⟩
    rw [← hx, ← hy] at h1
    have hx0 : 0 ≤ x := hx ▸ norm_nonneg _
    have hy0 : 0 ≤ y := hy ▸ norm_nonneg _
    have h3 : (0 : ℝ) ≤ 2 ^ m := by positivity
    show (p.1 ^ (m + 1))⁻¹ * ‖cliffordPairingC m _ _‖ ≤
      2 ^ m * ((p.1 ^ (m + 1))⁻¹ * ‖cliffordWaveletTransform ψ f p.1 p.2‖ ^ 2 +
        (p.1 ^ (m + 1))⁻¹ * ‖cliffordWaveletTransform ψ g p.1 p.2‖ ^ 2)
    rw [← hx, ← hy, ← hw]
    rw [← hw] at h0
    calc w * ‖cliffordPairingC m _ _‖ ≤ w * (2 ^ m * x * y) := by gcongr
      _ ≤ 2 ^ m * (w * x ^ 2 + w * y ^ 2) := by
        have : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left this (mul_nonneg h0 h3)
        nlinarith

/-- `(a, b) ↦ a^{−(m+1)} (T_ψ f(a, b))† T_ψ g(a, b)` is integrable on `(0, ∞) × ℝᵐ`, `ψ` admissible. -/
theorem integrable_smul_cliffordPairingC_cliffordWaveletTransform (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f g : 𝓢(E, V)) :
    Integrable (fun p : ℝ × E => ((p.1 ^ (m + 1))⁻¹ : ℝ) •
        cliffordPairingC m (cliffordWaveletTransform ψ f p.1 p.2) (cliffordWaveletTransform ψ g p.1 p.2))
      ((volume.restrict (Set.Ioi 0)).prod volume) :=
  integrable_smul_cliffordPairingC_of_integrable_norm_sq (integrable_inv_mul_norm_sq_cliffordWaveletTransform hm hψ f)
    (integrable_inv_mul_norm_sq_cliffordWaveletTransform hm hψ g)

/-- **The Parseval formula in the source's order**:
`∫_{ℝᵐ} ∫₀^∞ (T_ψ f(a, b))† T_ψ g(a, b) da/a^{m+1} db = C ∫ f† g`. -/
theorem integral_integral_cliffordWaveletTransform_pairing (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f g : 𝓢(E, V)) :
    ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordPairingC m (cliffordWaveletTransform ψ f a b) (cliffordWaveletTransform ψ g a b) =
      C • ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [← integral_cliffordWaveletTransform_pairing hm hψ f g,
    ← integral_integral_swap (integrable_smul_cliffordPairingC_cliffordWaveletTransform hm hψ f g)]
  simp only [integral_smul]

/-- **The inner product** `[F, G] = C^{−1} ∫_{ℝᵐ} ∫₀^∞ F(a, b)† G(a, b) da/a^{m+1} db` on `ℂ_m`-valued
functions of `(a, b) ∈ (0, ∞) × ℝᵐ`. -/
def cliffordWaveletBracket (C : ℝ) (F G : ℝ → E → V) : V :=
  C⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (F a b) (G a b)

/-- **The Parseval formula** `[T_ψ f, T_ψ g] = ∫ f† g` for Schwartz signals, `C ≠ 0`. -/
theorem cliffordWaveletBracket_eq (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (hC : C ≠ 0) (f g : 𝓢(E, V)) :
    cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [cliffordWaveletBracket, integral_integral_cliffordWaveletTransform_pairing hm hψ f g, smul_smul,
    inv_mul_cancel₀ hC, one_smul]

/-- `(T_ψ g(a, b))† = ∫ g† ψ^{a,b}`. -/
theorem cliffordDagger_cliffordWaveletTransform (ψ g : E → V) (a : ℝ) (b : E) :
    cliffordDagger m (cliffordWaveletTransform ψ g a b) =
      ∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordWaveletFamily ψ a b x) := by
  rw [cliffordWaveletTransform, cliffordDagger_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [cliffordPairingC_apply, cliffordDagger_mul, cliffordDagger_cliffordDagger]

/-- **The reconstruction formula, weak form**: for Schwartz signals `f`, `g` and `C ≠ 0`,
`C^{−1} ∫_{ℝᵐ} ∫₀^∞ (∫ g† ψ^{a,b}) T_ψ f(a, b) da/a^{m+1} db = ∫ g† f`, the pairing with `g` of
`f = C^{−1} ∫∫ ψ^{a,b} T_ψ f(a, b) da/a^{m+1} db`. -/
theorem cliffordWaveletTransform_reconstruction (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0) (f g : 𝓢(E, V)) :
    C⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordWaveletFamily ψ a b x))
          (cliffordWaveletTransform ψ f a b) =
      ∫ x, cliffordPairingC m (g x) (f x) := by
  simp_rw [← cliffordDagger_cliffordWaveletTransform]
  exact cliffordWaveletBracket_eq hm hψ hC g f

/-- **The reproducing kernel** `K(a, b; ã, b̃) = T_ψ ψ^{a,b}(ã, b̃) = ∫ (ψ^{ã,b̃})† ψ^{a,b}`. -/
def cliffordWaveletKernelFunction (ψ : E → V) (a : ℝ) (b : E) (a' : ℝ) (b' : E) : V :=
  cliffordWaveletTransform ψ (cliffordWaveletFamily ψ a b) a' b'

/-- **The reproducing property** for a Schwartz signal:
`T_ψ f(a, b) = [K(a, b; ·, ·), T_ψ f] = C^{−1} ∫∫ K(a, b; ã, b̃)† T_ψ f(ã, b̃) dã/ã^{m+1} db̃`. -/
theorem cliffordWaveletTransform_eq_cliffordWaveletBracket_kernel (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ f a b =
      cliffordWaveletBracket C (cliffordWaveletKernelFunction ψ a b) (cliffordWaveletTransform ψ f) := by
  have h := cliffordWaveletBracket_eq hm hψ hC (cliffordWaveletFamilySchwartz m ψ ha b) f
  rw [cliffordWaveletTransform]
  exact h.symm

/-! ## The Parseval formula with the source's Fourier transform -/

/-- **Plancherel with the source's Fourier transform**: `(2π)^{−m} ∫ f̂† ĝ = ∫ f† g`. -/
theorem integral_cliffordPairingC_cliffordHat (f g : 𝓢(E, V)) :
    (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat f u) (cliffordHat g u) =
      ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [← integral_sesq_fourier_fourier f g (cliffordPairingC m),
    integral_eq_pow_smul_integral_comp_smul volume _ (show (0 : ℝ) < 2 * π by positivity),
    finrank_euclideanSpace_fin, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat]

/-- The kernel `ψ̂(v) ψ̂(v)†` of the admissibility condition, with the source's Fourier transform. -/
def cliffordWaveletHatKernel (ψ : E → V) (v : E) : V :=
  cliffordCoordMul (cliffordHat ψ v) (cliffordDagger m (cliffordHat ψ v))

/-- **The admissibility condition with the source's Fourier transform**: for `u ≠ 0`,
`∫₀^∞ a^{−1} f̂(u)† ψ̂(a u) ψ̂(a u)† ĝ(u) da = C f̂(u)† ĝ(u)`. -/
theorem integral_cliffordWaveletHatKernel {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (f g : 𝓢(E, V)) {u : E} (hu : u ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordPairingC m (cliffordHat f u)
        (cliffordCoordMul (cliffordWaveletHatKernel ψ (a • u)) (cliffordHat g u)) =
      C • cliffordPairingC m (cliffordHat f u) (cliffordHat g u) := by
  have h2π : (2 * π) ≠ 0 := by positivity
  have hξ : ((2 * π)⁻¹ • u) ≠ 0 := smul_ne_zero (inv_ne_zero h2π) hu
  have hu' : (2 * π) • ((2 * π)⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ h2π, one_smul]
  have key : ∀ a : ℝ, (2 * π) • (a • ((2 * π)⁻¹ • u)) = a • u := fun a => by
    rw [smul_comm, hu']
  calc ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordPairingC m (cliffordHat f u)
        (cliffordCoordMul (cliffordWaveletHatKernel ψ (a • u)) (cliffordHat g u))
      = ∫ a in Set.Ioi (0 : ℝ), cliffordWaveletScaleIntegrand ψ f g a ((2 * π)⁻¹ • u) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
        rw [cliffordWaveletScaleIntegrand, fourier_eq_cliffordHat, fourier_eq_cliffordHat, fourier_eq_cliffordHat,
          key, hu']
        rfl
    _ = C • cliffordPairingC m (𝓕 f ((2 * π)⁻¹ • u)) (𝓕 g ((2 * π)⁻¹ • u)) :=
        integral_cliffordWaveletScaleIntegrand hψ f g hξ
    _ = _ := by rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat, hu']

/-- **The second line of the Parseval chain, corrected**:
`[T_ψ f, T_ψ g] = C^{−1}/(2π)ᵐ ∫_{ℝᵐ} ∫₀^∞ f̂(u)† ψ̂(a u) ψ̂(a u)† ĝ(u) da/a du`. -/
theorem cliffordWaveletBracket_eq_integral_cliffordHat (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f g : 𝓢(E, V)) :
    cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      (C⁻¹ * ((2 * π) ^ m)⁻¹) • ∫ u, ∫ a in Set.Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m (cliffordHat f u) (cliffordCoordMul (cliffordWaveletHatKernel ψ (a • u)) (cliffordHat g u)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [cliffordWaveletBracket, integral_integral_cliffordWaveletTransform_pairing hm hψ f g, mul_smul,
    integral_congr_ae (((volume : Measure E).ae_ne 0).mono fun u hu => integral_cliffordWaveletHatKernel hψ f g hu),
    integral_smul, smul_comm (((2 * π) ^ m)⁻¹ : ℝ) C, integral_cliffordPairingC_cliffordHat]

/-- **The first line of the Parseval chain, corrected**:
`[T_ψ f, T_ψ g] = C^{−1}/(2π)^{2m} ∫_{ℝᵐ} ∫₀^∞ ((ψ̂(a ·))† f̂)^(−b)† ((ψ̂(a ·))† ĝ)^(−b) da/a db`. -/
theorem cliffordWaveletBracket_eq_integral_cliffordHat_neg (ψ f g : 𝓢(E, V)) (C : ℝ) :
    cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      (C⁻¹ * ((2 * π) ^ (2 * m))⁻¹) • ∫ b, ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordPairingC m
        (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m (cliffordHat ψ (a • u))) (cliffordHat f u)) (-b))
        (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m (cliffordHat ψ (a • u))) (cliffordHat g u)) (-b)) := by
  rw [cliffordWaveletBracket, mul_smul]
  refine congrArg (fun z : V => C⁻¹ • z) ?_
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  dsimp only
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha' : (0 : ℝ) < a := ha
  rw [(cliffordWaveletTransform_eq_cliffordHat_dilate ψ f ha' b).2,
    (cliffordWaveletTransform_eq_cliffordHat_dilate ψ g ha' b).2, cliffordPairingC_real_smul]
  simp only [smul_smul]
  congr 1
  have h1 : a ^ ((m : ℝ) / 2) * a ^ ((m : ℝ) / 2) = a ^ m := by
    rw [← Real.rpow_add ha', ← Real.rpow_natCast]
    congr 1
    ring
  rw [div_mul_div_comm, h1, pow_mul, sq]
  field_simp
  ring_nf
  rw [show (4 : ℝ) ^ m = 2 ^ (m * 2) by rw [pow_mul']; norm_num]

/-- The integrand `f̂(v)† ψ̂(a v) ψ̂(a v)† ĝ(v)` of the second line of the Parseval chain. -/
def cliffordWaveletChainIntegrand (ψ f g : E → V) (v : E) (a : ℝ) : V :=
  cliffordPairingC m (cliffordHat f v) (cliffordCoordMul (cliffordWaveletHatKernel ψ (a • v)) (cliffordHat g v))

/-- **The second line of the Parseval chain as printed** (p. 9):
`C^{−1}/(2π)ᵐ ∫_{ℝᵐ} ∫₀^∞ f̂(u)† ψ̂(a u) ψ̂(a u)† ĝ(u) da/a^{m+1} du`. -/
def cliffordWaveletPrintedParseval (ψ : E → V) (C : ℝ) (f g : E → V) : V :=
  (C⁻¹ * ((2 * π) ^ m)⁻¹) • ∫ u, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
    cliffordWaveletChainIntegrand ψ f g u a

/-- `(f(·/λ))^(u) = λᵐ f̂(λu)`, `λ > 0`. -/
theorem cliffordHat_comp_inv_smul (f : E → V) {c : ℝ} (hc : 0 < c) (u : E) :
    cliffordHat (fun x => f (c⁻¹ • x)) u = (c ^ m) • cliffordHat f (c • u) := by
  rw [cliffordHat, cliffordHat]
  have h := Measure.integral_comp_smul volume
    (fun x : E => Complex.exp (-(Complex.I * ⟪x, u⟫)) • f (c⁻¹ • x)) c
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hc] at h
  have h' : ∫ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) • f (c⁻¹ • x) =
      (c ^ m) • ∫ y : E, Complex.exp (-(Complex.I * ⟪c • y, u⟫)) • f (c⁻¹ • c • y) := by
    rw [h, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [h']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, real_inner_smul_left, real_inner_smul_right]

/-- The chain integrand of the dilated signals `f(·/λ)`, `g(·/λ)`. -/
theorem cliffordWaveletChainIntegrand_comp_inv_smul (ψ f g : E → V) {c : ℝ} (hc : 0 < c) (u : E) (a : ℝ) :
    cliffordWaveletChainIntegrand ψ (fun x => f (c⁻¹ • x)) (fun x => g (c⁻¹ • x)) u a =
      (c ^ m * c ^ m) • cliffordWaveletChainIntegrand ψ f g (c • u) (c⁻¹ * a) := by
  rw [cliffordWaveletChainIntegrand, cliffordWaveletChainIntegrand, cliffordHat_comp_inv_smul _ hc,
    cliffordHat_comp_inv_smul _ hc, cliffordCoordMul_real_smul_right, cliffordPairingC_real_smul, smul_smul]
  congr 4
  field_simp

/-- **The printed second line is invariant under dilations of the signals**: with
`f_λ(x) = f(x/λ)`, `λ > 0`, the printed expression takes the same value at `(f_λ, g_λ)` as at `(f, g)`. -/
theorem cliffordWaveletPrintedParseval_comp_inv_smul (ψ : E → V) (C : ℝ) (f g : E → V) {c : ℝ} (hc : 0 < c) :
    cliffordWaveletPrintedParseval ψ C (fun x => f (c⁻¹ • x)) (fun x => g (c⁻¹ • x)) =
      cliffordWaveletPrintedParseval ψ C f g := by
  rw [cliffordWaveletPrintedParseval, cliffordWaveletPrintedParseval]
  congr 1
  set R := cliffordWaveletChainIntegrand ψ f g
  have hin : ∀ v : E, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • R v (c⁻¹ * a) =
      (c ^ m)⁻¹ • ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • R v a := fun v => by
    have h := integral_comp_mul_left_Ioi (fun t : ℝ => ((c * t) ^ (m + 1))⁻¹ • R v t) (0 : ℝ)
      (inv_pos.2 hc)
    rw [mul_zero, inv_inv] at h
    have h2 : ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • R v (c⁻¹ * a) =
        ∫ a in Set.Ioi (0 : ℝ), ((c * (c⁻¹ * a)) ^ (m + 1))⁻¹ • R v (c⁻¹ * a) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [h2, h, ← integral_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    simp only [smul_smul]
    congr 1
    rw [mul_pow, mul_inv, ← mul_assoc, pow_succ, mul_inv]
    field_simp
  have hout := Measure.integral_comp_smul volume
    (fun v : E => ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • R v a) c
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hc] at hout
  calc ∫ u, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordWaveletChainIntegrand ψ (fun x => f (c⁻¹ • x)) (fun x => g (c⁻¹ • x)) u a
      = ∫ u, (c ^ m * c ^ m) • ((c ^ m)⁻¹ • ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • R (c • u) a) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [← hin, ← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
        rw [cliffordWaveletChainIntegrand_comp_inv_smul ψ f g hc, smul_comm]
    _ = ∫ v, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • R v a := by
        simp only [smul_smul]
        rw [integral_smul, hout, smul_smul]
        rw [show c ^ m * c ^ m * (c ^ m)⁻¹ * (c ^ m)⁻¹ = 1 by field_simp, one_smul]

/-- `[∫ f† f]₀ = ∫ |f|² > 0` for a nonzero Schwartz `f`. -/
theorem integral_cliffordPairingC_self_empty_ne_zero {f : 𝓢(E, V)} (hf : f ≠ 0) :
    (∫ x, cliffordPairingC m (f x) (f x)) ∅ ≠ 0 := by
  have hI : Integrable fun x => cliffordPairingC m (f x) (f x) :=
    ((f.integrable.norm.const_mul (2 ^ m)).mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono'
      (Continuous.comp (g := fun p : V × V => cliffordPairingC m p.1 p.2) (f := fun x => (f x, f x))
        continuous_cliffordPairingC (f.continuous.prodMk f.continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (norm_cliffordPairingC_le _ _).trans (by
        gcongr; exact SchwartzMap.norm_le_seminorm ℝ _ x))
  rw [← cliffordEmptyCoordL_apply, ← (cliffordEmptyCoordL m).integral_comp_comm hI]
  simp_rw [cliffordEmptyCoordL_apply, cliffordPairingC_self_empty]
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  intro h0
  apply hf
  have hint : Integrable fun x => ‖f x‖ ^ 2 := (f.memLp 2).integrable_norm_pow two_ne_zero
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1 h0
  have hcont : Continuous fun x => ‖f x‖ ^ 2 := f.continuous.norm.pow 2
  have heq := (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hae
  ext x : 1
  have h2 : ‖f x‖ ^ 2 = 0 := congrFun heq x
  rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)]
  rfl

/-- **The printed second line of the Parseval chain is false** (p. 9): for an admissible `ψ` with
`C ≠ 0`, it does not equal `[T_ψ f, T_ψ g]` for all Schwartz signals, since it is invariant under
the dilations `f ↦ f(·/λ)` while `[T_ψ f, T_ψ f] = ∫ f† f` scales like `λᵐ`. -/
theorem not_forall_cliffordWaveletBracket_eq_printedParseval (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0) {f₀ : 𝓢(E, V)} (hf₀ : f₀ ≠ 0) :
    ¬ ∀ f g : 𝓢(E, V), cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      cliffordWaveletPrintedParseval ψ C f g := by
  intro h
  set f₂ := schwartzDilation E V (2⁻¹) (inv_ne_zero two_ne_zero) f₀
  have h1 := h f₂ f₂
  have hco : (⇑f₂ : E → V) = fun x => f₀ ((2 : ℝ)⁻¹ • x) := rfl
  rw [cliffordWaveletBracket_eq hm hψ hC, hco, cliffordWaveletPrintedParseval_comp_inv_smul ψ C _ _ two_pos,
    ← h f₀ f₀, cliffordWaveletBracket_eq hm hψ hC,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => cliffordPairingC m (f₀ x) (f₀ x)) zero_le_two,
    finrank_euclideanSpace_fin] at h1
  have h2 := congrArg (fun v : V => v ∅) h1
  simp only [PiLp.smul_apply] at h2
  have hne := integral_cliffordPairingC_self_empty_ne_zero hf₀
  have h3 : ((2 : ℝ) ^ m - 1) • (∫ x, cliffordPairingC m (f₀ x) (f₀ x)) ∅ = 0 := by
    rw [sub_smul, one_smul, h2, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · have : (1 : ℝ) < 2 ^ m := one_lt_pow₀ one_lt_two hm.ne'
    linarith
  · exact hne h4

end CliffordAnalysis
