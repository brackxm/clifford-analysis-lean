/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Schur test on `L²`

For an s-finite measure `μ` on `X` and an operator-valued kernel `k : X → X → (V →L[ℝ] W)` with
`∫ ‖k(ξ, ζ)‖ dμ(ζ) ≤ A` for every `ξ` and `∫ ‖k(ξ, ζ)‖ dμ(ξ) ≤ A` for every `ζ`, the integral
operator `f ↦ (ξ ↦ ∫ k(ξ, ζ) f(ζ) dμ(ζ))` is bounded on `L²` with norm at most `A`.

* `lintegral_sq_lintegral_mul_le`: the scalar estimate
  `∫ (∫ K(ξ, ζ) g(ζ) dζ)² dξ ≤ A² ∫ g²` for `K, g ≥ 0`, by Cauchy–Schwarz in `ζ` and Tonelli.
* `ae_integrable_schurIntegral`, `memLp_schurIntegral`, `eLpNorm_schurIntegral_le`: for
  `f ∈ L²` the integrals converge for a.e. `ξ` and define an `L²` function of norm `≤ A ‖f‖₂`.
* `schurOperator`: the bounded operator `Lp V 2 μ →L[ℝ] Lp W 2 μ`, with its a.e. formula
  (`schurOperator_apply`) and the bound `‖schurOperator‖ ≤ A` (`norm_schurOperator_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace ClassicalAnalysis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- `a^{1/2} (a b²)^{1/2} = a b`. -/
theorem rpow_half_mul_rpow_half (a b : ℝ≥0∞) :
    a ^ (1 / 2 : ℝ) * (a * b ^ 2) ^ (1 / 2 : ℝ) = a * b := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- `(a^{1/2} b^{1/2})² = a b`. -/
theorem sq_rpow_half_mul_rpow_half (a b : ℝ≥0∞) :
    (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ^ 2 = a * b := by
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- **The scalar Schur test**: for `K ≥ 0` with `∫ K(ξ, ·) ≤ A` and `∫ K(·, ζ) ≤ A`,
`∫ (∫ K(ξ, ζ) g(ζ) dζ)² dξ ≤ A² ∫ g²`. -/
theorem lintegral_sq_lintegral_mul_le {K : X → X → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod μ)) {A : ℝ≥0∞}
    (h1 : ∀ ξ, ∫⁻ ζ, K ξ ζ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, K ξ ζ ∂μ ≤ A) {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) :
    ∫⁻ ξ, (∫⁻ ζ, K ξ ζ * g ζ ∂μ) ^ 2 ∂μ ≤ A ^ 2 * ∫⁻ ζ, g ζ ^ 2 ∂μ := by
  have hKl : ∀ᵐ ξ ∂μ, AEMeasurable (K ξ) μ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hK.ae_eq_mk] with ξ hξ
    exact ⟨fun ζ => hK.mk _ (ξ, ζ), hK.measurable_mk.comp measurable_prodMk_left, hξ⟩
  have hKg : AEMeasurable (fun p : X × X => K p.1 p.2 * g p.2 ^ 2) (μ.prod μ) :=
    hK.mul ((hg.pow_const 2).comp_snd)
  -- Cauchy–Schwarz in `ζ`
  have hcs : ∀ᵐ ξ ∂μ, (∫⁻ ζ, K ξ ζ * g ζ ∂μ) ^ 2 ≤ A * ∫⁻ ζ, K ξ ζ * g ζ ^ 2 ∂μ := by
    filter_upwards [hKl] with ξ hξ
    have hh := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hξ (hξ.mul (hg.pow_const 2))
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [Pi.mul_apply, rpow_half_mul_rpow_half] at hh
    calc (∫⁻ ζ, K ξ ζ * g ζ ∂μ) ^ 2
        ≤ ((∫⁻ ζ, K ξ ζ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ζ, K ξ ζ * g ζ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ bot_le hh 2
      _ = (∫⁻ ζ, K ξ ζ ∂μ) * ∫⁻ ζ, K ξ ζ * g ζ ^ 2 ∂μ := sq_rpow_half_mul_rpow_half _ _
      _ ≤ A * ∫⁻ ζ, K ξ ζ * g ζ ^ 2 ∂μ := by gcongr; exact h1 ξ
  calc ∫⁻ ξ, (∫⁻ ζ, K ξ ζ * g ζ ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ ξ, A * ∫⁻ ζ, K ξ ζ * g ζ ^ 2 ∂μ ∂μ := lintegral_mono_ae hcs
    _ = A * ∫⁻ ξ, ∫⁻ ζ, K ξ ζ * g ζ ^ 2 ∂μ ∂μ := lintegral_const_mul'' _ hKg.lintegral_prod_right'
    _ = A * ∫⁻ ζ, ∫⁻ ξ, K ξ ζ * g ζ ^ 2 ∂μ ∂μ := by
        rw [lintegral_lintegral_swap (f := fun ξ ζ => K ξ ζ * g ζ ^ 2) hKg]
    _ ≤ A * ∫⁻ ζ, A * g ζ ^ 2 ∂μ := by
        gcongr A * ?_
        refine lintegral_mono_ae ?_
        have hKr : ∀ᵐ ζ ∂μ, AEMeasurable (fun ξ => K ξ ζ) μ := by
          have hs := hK.comp_quasiMeasurePreserving
            (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
          filter_upwards [Measure.ae_ae_of_ae_prod hs.ae_eq_mk] with ζ hζ
          exact ⟨fun ξ => hs.mk _ (ζ, ξ), hs.measurable_mk.comp measurable_prodMk_left, hζ⟩
        filter_upwards [hKr] with ζ hζ
        rw [lintegral_mul_const'' _ hζ]
        gcongr
        exact h2 ζ
    _ = A ^ 2 * ∫⁻ ζ, g ζ ^ 2 ∂μ := by
        rw [lintegral_const_mul'' _ (hg.pow_const 2), ← mul_assoc, sq]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The Schur integral `ξ ↦ ∫ k(ξ, ζ) f(ζ) dμ(ζ)` of a kernel `k` and a function `f`. -/
def schurIntegral (μ : Measure X) (k : X → X → V →L[ℝ] W) (f : X → V) (ξ : X) : W :=
  ∫ ζ, k ξ ζ (f ζ) ∂μ

variable {k : X → X → V →L[ℝ] W}

omit [SFinite μ] in
/-- The integrand `(ξ, ζ) ↦ k(ξ, ζ) f(ζ)` is a.e. strongly measurable on the product. -/
theorem aestronglyMeasurable_kernel_apply (hk : AEStronglyMeasurable (Function.uncurry k)
    (μ.prod μ)) {f : X → V} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun p : X × X => k p.1 p.2 (f p.2)) (μ.prod μ) :=
  (ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂ (hf.comp_snd) hk

/-- The `L²` estimate behind the Schur test, for the kernel `‖k‖ₑ`:
`∫ (∫ ‖k(ξ, ζ)‖ ‖f(ζ)‖ dζ)² dξ ≤ A² ∫ ‖f‖²`. -/
theorem lintegral_sq_lintegral_enorm_le (hk : AEStronglyMeasurable (Function.uncurry k)
    (μ.prod μ)) {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A)
    {f : X → V} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ ξ, (∫⁻ ζ, ‖k ξ ζ‖ₑ * ‖f ζ‖ₑ ∂μ) ^ 2 ∂μ ≤ (A : ℝ≥0∞) ^ 2 * ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 ∂μ :=
  lintegral_sq_lintegral_mul_le (K := fun ξ ζ => ‖k ξ ζ‖ₑ) hk.enorm h1 h2 hf.enorm

omit [SFinite μ] [NormedSpace ℝ V] in
/-- `∫ ‖f‖ₑ² < ∞` for `f ∈ L²`. -/
theorem lintegral_enorm_sq_lt_top {f : X → V} (hf : MemLp f 2 μ) :
    ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 ∂μ < ∞ := by
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable] at h
  simp only [ENNReal.toReal_ofNat] at h
  have h' := ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2) |>.1 h
  simpa only [ENNReal.rpow_two] using h'

/-- **The Schur integrals converge**: for `f ∈ L²`, `ζ ↦ k(ξ, ζ) f(ζ)` is integrable for a.e.
`ξ`. -/
theorem ae_integrable_schurIntegral (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A)
    {f : X → V} (hf : MemLp f 2 μ) :
    ∀ᵐ ξ ∂μ, Integrable (fun ζ => k ξ ζ (f ζ)) μ := by
  have hb := lintegral_sq_lintegral_enorm_le hk h1 h2 hf.aestronglyMeasurable
  have hfin : ∫⁻ ξ, (∫⁻ ζ, ‖k ξ ζ‖ₑ * ‖f ζ‖ₑ ∂μ) ^ 2 ∂μ < ∞ :=
    hb.trans_lt (ENNReal.mul_lt_top (by simp) (lintegral_enorm_sq_lt_top hf))
  have hmeas : AEMeasurable (fun ξ => (∫⁻ ζ, ‖k ξ ζ‖ₑ * ‖f ζ‖ₑ ∂μ) ^ 2) μ :=
    ((hk.enorm.mul hf.aestronglyMeasurable.enorm.comp_snd).lintegral_prod_right').pow_const 2
  filter_upwards [ae_lt_top' hmeas hfin.ne,
    (aestronglyMeasurable_kernel_apply hk hf.aestronglyMeasurable).prodMk_left] with ξ hξ hm
  refine ⟨hm, ?_⟩
  have hlt : ∫⁻ ζ, ‖k ξ ζ‖ₑ * ‖f ζ‖ₑ ∂μ < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    simp [h] at hξ
  refine lt_of_le_of_lt (lintegral_mono fun ζ => ?_) hlt
  exact (k ξ ζ).le_opENorm (f ζ)

/-- **The Schur bound**: `‖ξ ↦ ∫ k(ξ, ζ) f(ζ) dζ‖₂ ≤ A ‖f‖₂`. -/
theorem eLpNorm_schurIntegral_le (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A)
    {f : X → V} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (schurIntegral μ k f) 2 μ ≤ A * eLpNorm f 2 μ := by
  have hT : AEStronglyMeasurable (schurIntegral μ k f) μ :=
    (aestronglyMeasurable_kernel_apply hk hf).integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hT,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat]
  have hpt : ∀ ξ, ‖schurIntegral μ k f ξ‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ ζ, ‖k ξ ζ‖ₑ * ‖f ζ‖ₑ ∂μ) ^ 2 := by
    intro ξ
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    gcongr
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun ζ => (k ξ ζ).le_opENorm (f ζ))
  calc (∫⁻ ξ, ‖schurIntegral μ k f ξ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      ≤ ((A : ℝ≥0∞) ^ 2 * ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        gcongr
        exact (lintegral_mono hpt).trans (lintegral_sq_lintegral_enorm_le hk h1 h2 hf)
    _ = A * (∫⁻ ζ, ‖f ζ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        simp only [← ENNReal.rpow_natCast]
        norm_num

/-- For `f ∈ L²` the Schur integral is in `L²`. -/
theorem memLp_schurIntegral (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A)
    {f : X → V} (hf : MemLp f 2 μ) : MemLp (schurIntegral μ k f) 2 μ :=
  (eLpNorm_schurIntegral_le hk h1 h2 hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (by simp) hf.eLpNorm_lt_top)

/-- The Schur integral is additive (almost everywhere) on `L²`. -/
theorem schurIntegral_add_ae (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A)
    {f g h : X → V} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : h =ᵐ[μ] f + g) :
    schurIntegral μ k h =ᵐ[μ] schurIntegral μ k f + schurIntegral μ k g := by
  filter_upwards [ae_integrable_schurIntegral hk h1 h2 hf,
    ae_integrable_schurIntegral hk h1 h2 hg] with ξ hfξ hgξ
  simp only [schurIntegral, Pi.add_apply]
  rw [← integral_add hfξ hgξ]
  refine integral_congr_ae ?_
  filter_upwards [hh] with ζ hζ
  rw [hζ, Pi.add_apply, map_add]

omit [SFinite μ] in
/-- The Schur integral is homogeneous (almost everywhere). -/
theorem schurIntegral_smul_ae {f h : X → V} (c : ℝ) (hh : h =ᵐ[μ] c • f) :
    schurIntegral μ k h =ᵐ[μ] c • schurIntegral μ k f := by
  refine Eventually.of_forall fun ξ => ?_
  simp only [schurIntegral, Pi.smul_apply]
  rw [← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hh] with ζ hζ
  rw [hζ, Pi.smul_apply, map_smul]

/-- **The Schur operator** `f ↦ (ξ ↦ ∫ k(ξ, ζ) f(ζ) dμ(ζ))` on `L²(μ)`, for a kernel with
`∫ ‖k(ξ, ·)‖ ≤ A` and `∫ ‖k(·, ζ)‖ ≤ A`. -/
def schurOperator (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A) :
    Lp V 2 μ →L[ℝ] Lp W 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_schurIntegral hk h1 h2 (Lp.memLp f)).toLp (schurIntegral μ k f)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _
          (schurIntegral_add_ae hk h1 h2 (Lp.memLp f) (Lp.memLp g) (Lp.coeFn_add f g))
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (schurIntegral_smul_ae c (Lp.coeFn_smul c f)) }
    A fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top f))
        (eLpNorm_schurIntegral_le hk h1 h2 (Lp.aestronglyMeasurable f))

/-- The Schur operator is the Schur integral almost everywhere. -/
theorem schurOperator_apply (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A)
    (f : Lp V 2 μ) :
    schurOperator hk h1 h2 f =ᵐ[μ] fun ξ => ∫ ζ, k ξ ζ (f ζ) ∂μ :=
  MemLp.coeFn_toLp (memLp_schurIntegral hk h1 h2 (Lp.memLp f))

/-- **The Schur test**: `‖schurOperator‖ ≤ A`. -/
theorem norm_schurOperator_le (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A) (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A) :
    ‖schurOperator hk h1 h2‖ ≤ A :=
  LinearMap.mkContinuous_norm_le _ A.2 _

end ClassicalAnalysis
