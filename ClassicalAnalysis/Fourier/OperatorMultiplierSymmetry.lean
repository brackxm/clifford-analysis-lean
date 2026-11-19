/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.OperatorMultiplierL2
public import ClassicalAnalysis.Fourier.UnitaryFourier

/-!
# Fourier multipliers on `L²(ℝⁿ; F)` commute with translations and dilations

For a complete complex inner product space `F` and `ℝⁿ = EuclideanSpace ℝ (Fin n)`:

* `translateL2 a` — the translation `f ↦ f(· − a)` on `L²`; `fourier_translateL2` — **the Fourier
  transform of a translate** is `e^{−2πi⟨a, ξ⟩}𝓕f`, so every Fourier multiplier commutes with
  translations (`opFourierMultiplierL2_translateL2`);
* `coeFn_dilationL2` — the dilation `dilationL2` (`ClassicalAnalysis/Fourier/UnitaryFourier.lean`)
  is `f ↦ f(λ ·)` almost everywhere; `fourier_dilationL2` — its Fourier transform is
  `λ⁻ⁿ (𝓕f)(·/λ)`, so a multiplier whose symbol is homogeneous of degree `0` commutes with
  dilations (`opFourierMultiplierL2_dilationL2`).

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap Filter Module
open scoped ComplexInnerProductSpace RealInnerProductSpace ENNReal

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

local notation "L2" => Lp F 2 (volume : Measure 𝔼)

omit [CompleteSpace F] in
/-- Two continuous maps on `L²` agreeing on the Schwartz functions agree. -/
theorem eq_of_schwartz {G : Type*} [TopologicalSpace G] [T2Space G] {A B : L2 → G}
    (hA : Continuous A) (hB : Continuous B) (h : ∀ f : 𝓢(𝔼, F), A (f.toLp 2) = B (f.toLp 2))
    (g : L2) : A g = B g :=
  congrFun ((SchwartzMap.denseRange_toLpCLM (E := 𝔼) (F := F) (p := 2)
    (μ := (volume : Measure 𝔼)) ENNReal.ofNat_ne_top).equalizer hA hB (funext h)) g

omit [CompleteSpace F] in
/-- A scalar symbol commutes with every operator-valued symbol. -/
theorem opSymbolMulL2_comm_smul_one {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ) {s : 𝔼 → ℂ}
    (hs : AEStronglyMeasurable s volume) {C : ℝ} (hC : ∀ ξ, ‖s ξ‖ ≤ C) (g : L2) :
    opSymbolMulL2 σ (opSymbolMulL2 (fun ξ => s ξ • (1 : F →L[ℂ] F)) g) =
      opSymbolMulL2 (fun ξ => s ξ • (1 : F →L[ℂ] F)) (opSymbolMulL2 σ g) := by
  have hs1 := IsL2Symbol.smul_const hs hC (1 : F →L[ℂ] F)
  have h : (fun ξ => σ ξ * s ξ • (1 : F →L[ℂ] F)) = fun ξ => s ξ • (1 : F →L[ℂ] F) * σ ξ :=
    funext fun ξ => by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [opSymbolMulL2_comp hσ hs1, opSymbolMulL2_comp hs1 hσ, h]

/-! ## Translations -/

/-- **The translation** `f ↦ f(· − a)` on `L²(ℝⁿ; F)`. -/
def translateL2 (a : 𝔼) : L2 →L[ℂ] L2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : 𝔼 => x - a)
    (measurePreserving_sub_right volume a)).toContinuousLinearMap

omit [CompleteSpace F] in
theorem coeFn_translateL2 (a : 𝔼) (g : L2) :
    (translateL2 a g : 𝔼 → F) =ᵐ[volume] fun x => g (x - a) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_right volume a)

omit [CompleteSpace F] in
theorem translateL2_toLp (a : 𝔼) (f : 𝓢(𝔼, F)) :
    translateL2 a (f.toLp 2) = (compSubConstCLM ℂ a f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateL2 a (f.toLp 2), (compSubConstCLM ℂ a f).coeFn_toLp 2 volume,
    (measurePreserving_sub_right (volume : Measure 𝔼) a).quasiMeasurePreserving.tendsto_ae.eventually
      (f.coeFn_toLp 2 volume)] with x h1 h2 h3
  rw [h1, h2, h3, compSubConstCLM_apply]

/-- The phase `e^{−2πi⟨a, ξ⟩}`. -/
abbrev translatePhase (a ξ : 𝔼) : ℂ := (Real.fourierChar (-⟪a, ξ⟫) : ℂ)

theorem aestronglyMeasurable_translatePhase (a : 𝔼) :
    AEStronglyMeasurable (translatePhase a) volume :=
  ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg).subtype_val
    ).aestronglyMeasurable

theorem norm_translatePhase (a ξ : 𝔼) : ‖translatePhase a ξ‖ ≤ 1 := by
  simp

/-- **The Fourier transform of a translate**: `𝓕[f(· − a)] = e^{−2πi⟨a, ξ⟩}𝓕f`. -/
theorem fourier_translateL2 (a : 𝔼) (g : L2) :
    𝓕 (translateL2 a g) = opSymbolMulL2 (fun ξ => translatePhase a ξ • (1 : F →L[ℂ] F)) (𝓕 g) := by
  refine eq_of_schwartz ((Lp.fourierTransformₗᵢ 𝔼 F).continuous.comp (translateL2 a).continuous)
    ((opSymbolMulL2 _).continuous.comp (Lp.fourierTransformₗᵢ 𝔼 F).continuous) (fun f => ?_) g
  have hs := IsL2Symbol.smul_const (aestronglyMeasurable_translatePhase a) (norm_translatePhase a)
    (1 : F →L[ℂ] F)
  change 𝓕 (translateL2 a (f.toLp 2)) = opSymbolMulL2 _ (𝓕 (f.toLp 2))
  rw [translateL2_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 (compSubConstCLM ℂ a f)).coeFn_toLp 2 volume,
    coeFn_opSymbolMulL2 hs ((𝓕 f).toLp 2), (𝓕 f).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ 𝔼) (f : 𝔼 → F) (-a)) ξ
  simp only [← sub_eq_add_neg] at h
  change VectorFourier.fourierIntegral _ _ _ (fun x => f (x - a)) ξ = _
  rw [show (fun x => f (x - a)) = (f : 𝔼 → F) ∘ fun v => v - a from rfl, h]
  rw [smul_apply, one_apply_eq_self, show (innerₗ 𝔼 (-a)) ξ = -⟪a, ξ⟫ from by rw [← inner_neg_left]; rfl]
  rfl

/-- **A Fourier multiplier commutes with translations**. -/
theorem opFourierMultiplierL2_translateL2 {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ) (a : 𝔼)
    (g : L2) : opFourierMultiplierL2 σ (translateL2 a g) =
      translateL2 a (opFourierMultiplierL2 σ g) := by
  refine (Lp.fourierTransformₗᵢ 𝔼 F).injective ?_
  change 𝓕 (opFourierMultiplierL2 σ (translateL2 a g)) =
    𝓕 (translateL2 a (opFourierMultiplierL2 σ g))
  rw [fourier_opFourierMultiplierL2, fourier_translateL2, fourier_translateL2,
    fourier_opFourierMultiplierL2, opSymbolMulL2_comm_smul_one hσ
      (aestronglyMeasurable_translatePhase a) (norm_translatePhase a)]

/-! ## Dilations -/

/-- **The dilation** is `f ↦ f(λ ·)` almost everywhere, `λ > 0`. -/
theorem coeFn_dilationL2 {a : ℝ} (ha : 0 < a) (g : L2) :
    (dilationL2 𝔼 F ha g : 𝔼 → F) =ᵐ[volume] fun x => g (a • x) := by
  have hq : QuasiMeasurePreserving (fun x : 𝔼 => a • x) volume volume :=
    (Measure.quasiMeasurePreserving_smul volume ha.ne')
  have hm : ∀ g : L2, MemLp (fun x => g (a • x)) 2 volume := fun g => by
    refine (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
      hq)).2 ?_
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)).comp_smul
      ha.ne'
  have hn : ∀ g : L2, ‖(hm g).toLp‖ = (a ^ finrank ℝ 𝔼)⁻¹ ^ (1 / 2 : ℝ) * ‖g‖ := fun g => by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg ((hm g).toLp)), ← Real.sqrt_sq
      (norm_nonneg g), ← Real.sqrt_mul (by positivity), L2_norm_sq_eq_integral (𝕜 := ℂ) (E := F),
      L2_norm_sq_eq_integral (𝕜 := ℂ) (E := F)]
    congr 1
    rw [integral_congr_ae (by filter_upwards [(hm g).coeFn_toLp] with x hx; rw [hx]),
      Measure.integral_comp_smul volume (fun x => ‖g x‖ ^ 2) a, abs_of_pos (by positivity),
      smul_eq_mul]
  let B : L2 →L[ℂ] L2 := LinearMap.mkContinuous
    { toFun := fun g => (hm g).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hq.tendsto_ae.eventually (Lp.coeFn_add f g)] with x hx
        rw [hx]; rfl
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hq.tendsto_ae.eventually (Lp.coeFn_smul c g)] with x hx
        rw [hx]; rfl }
    ((a ^ finrank ℝ 𝔼)⁻¹ ^ (1 / 2 : ℝ)) fun g => (hn g).le
  have hB : ∀ g, dilationL2 𝔼 F ha g = B g := eq_of_schwartz (dilationL2 𝔼 F ha).continuous
    B.continuous fun f => by
      rw [dilationL2_toLp]
      refine Lp.ext ?_
      filter_upwards [(schwartzDilation 𝔼 F a ha.ne' f).coeFn_toLp 2 volume,
        (hm (f.toLp 2)).coeFn_toLp, hq.tendsto_ae.eventually (f.coeFn_toLp 2 volume)]
        with x h1 h2 h3
      change _ = ((hm (f.toLp 2)).toLp _ : 𝔼 → F) x
      rw [h1, h2, h3, schwartzDilation_apply]
  rw [hB g]
  exact (hm g).coeFn_toLp

omit [CompleteSpace F] in
/-- `𝓕(f(a ·))(ξ) = a⁻ⁿ 𝓕f(ξ/a)` for a Schwartz function, `a > 0`. -/
theorem fourier_schwartzDilation_apply {a : ℝ} (ha : 0 < a) (f : 𝓢(𝔼, F)) (ξ : 𝔼) :
    𝓕 (schwartzDilation 𝔼 F a ha.ne' f) ξ = ((a ^ finrank ℝ 𝔼)⁻¹ : ℝ) • 𝓕 f (a⁻¹ • ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h := Measure.integral_comp_smul volume
    (fun x : 𝔼 => Real.fourierChar (-⟪x, a⁻¹ • ξ⟫) • f x) a
  rw [abs_of_pos (by positivity)] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [schwartzDilation_apply, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

/-- **The Fourier transform of a dilate**: `𝓕[f(a ·)] = a⁻ⁿ (𝓕f)(·/a)`, `a > 0`. -/
theorem fourier_dilationL2 {a : ℝ} (ha : 0 < a) (g : L2) :
    𝓕 (dilationL2 𝔼 F ha g) =
      (((a ^ finrank ℝ 𝔼)⁻¹ : ℝ) : ℂ) • dilationL2 𝔼 F (inv_pos.2 ha) (𝓕 g) := by
  refine eq_of_schwartz ((Lp.fourierTransformₗᵢ 𝔼 F).continuous.comp (dilationL2 𝔼 F ha).continuous)
    ((continuous_const_smul _).comp ((dilationL2 𝔼 F (inv_pos.2 ha)).continuous.comp
      (Lp.fourierTransformₗᵢ 𝔼 F).continuous)) (fun f => ?_) g
  change 𝓕 (dilationL2 𝔼 F ha (f.toLp 2)) = _ • dilationL2 𝔼 F (inv_pos.2 ha) (𝓕 (f.toLp 2))
  rw [dilationL2_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, dilationL2_toLp,
    ← toLp_two_smul]
  congr 1
  ext ξ
  rw [fourier_schwartzDilation_apply ha, smul_apply, schwartzDilation_apply, Complex.coe_smul]

/-- A symbol invariant under `ξ ↦ bξ` commutes with the dilation by `b`. -/
theorem opSymbolMulL2_dilationL2 {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ) {b : ℝ} (hb : 0 < b)
    (hh : ∀ ξ, σ (b • ξ) = σ ξ) (g : L2) :
    opSymbolMulL2 σ (dilationL2 𝔼 F hb g) = dilationL2 𝔼 F hb (opSymbolMulL2 σ g) := by
  have hq : QuasiMeasurePreserving (fun x : 𝔼 => b • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hb.ne'
  refine Lp.ext ?_
  filter_upwards [coeFn_opSymbolMulL2 hσ (dilationL2 𝔼 F hb g), coeFn_dilationL2 hb g,
    coeFn_dilationL2 hb (opSymbolMulL2 σ g), hq.tendsto_ae.eventually (coeFn_opSymbolMulL2 hσ g)]
    with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, hh]

/-- **A Fourier multiplier with a symbol homogeneous of degree `0` commutes with dilations**:
`T_σ[f(a ·)] = (T_σ f)(a ·)`, `a > 0`, for `σ(tξ) = σ(ξ)`, `t > 0`. -/
theorem opFourierMultiplierL2_dilationL2 {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ)
    (hh : ∀ t : ℝ, 0 < t → ∀ ξ, σ (t • ξ) = σ ξ) {a : ℝ} (ha : 0 < a) (g : L2) :
    opFourierMultiplierL2 σ (dilationL2 𝔼 F ha g) = dilationL2 𝔼 F ha (opFourierMultiplierL2 σ g) := by
  refine (Lp.fourierTransformₗᵢ 𝔼 F).injective ?_
  change 𝓕 (opFourierMultiplierL2 σ (dilationL2 𝔼 F ha g)) =
    𝓕 (dilationL2 𝔼 F ha (opFourierMultiplierL2 σ g))
  rw [fourier_opFourierMultiplierL2, fourier_dilationL2, fourier_dilationL2,
    fourier_opFourierMultiplierL2, map_smul,
    opSymbolMulL2_dilationL2 hσ (inv_pos.2 ha) (hh _ (inv_pos.2 ha))]

end ClassicalAnalysis
