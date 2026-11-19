/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.OperatorMultiplierL2

/-!
# Fourier multipliers of Schwartz functions are smooth

For a bounded measurable operator-valued symbol `σ` on `ℝⁿ` and a Schwartz function `f`, the
function `g(ξ) = σ(ξ)𝓕f(ξ)` is bounded by `C|𝓕f(ξ)|`, so `|ξ|ᵏ g` is integrable for every `k`:
no smoothness of `σ` is needed.

* `coeFn_opFourierMultiplierL2_schwartz` — the `L²` class of `T_σ f` has the representative
  `𝓕⁻g`;
* `contDiff_fourierInv_of_integrable_pow`, `fderiv_fourierInv_apply` — `𝓕⁻g` is smooth when every
  `|ξ|ᵏ g` is integrable, with `∂_v 𝓕⁻g = 𝓕⁻(2πi⟨ξ, v⟩ g)`;
* `exists_memLp_fourierInv` — for `g ∈ L¹ ∩ L²`, `𝓕⁻g ∈ L²` and its `L²` Fourier transform is `g`.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ComplexInnerProductSpace RealInnerProductSpace ENNReal

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

local notation "L2" => Lp F 2 (volume : Measure 𝔼)

variable {σ : EuclideanSpace ℝ (Fin n) → F →L[ℂ] F}

theorem aestronglyMeasurable_opSymbol_fourier (hσ : IsL2Symbol σ) (f : 𝓢(𝔼, F)) :
    AEStronglyMeasurable (fun ξ => σ ξ (𝓕 f ξ)) volume :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hσ.aestronglyMeasurable.prodMk (𝓕 f).continuous.aestronglyMeasurable)

/-- `|ξ|ᵏ σ(ξ)𝓕f(ξ)` is integrable for a Schwartz function `f` and every `k`. -/
theorem integrable_pow_mul_opSymbol_fourier (hσ : IsL2Symbol σ) (f : 𝓢(𝔼, F)) (k : ℕ) :
    Integrable (fun ξ => ‖ξ‖ ^ k * ‖σ ξ (𝓕 f ξ)‖) := by
  obtain ⟨C, hC⟩ := hσ.bdd
  refine (((𝓕 f).integrable_pow_mul volume k).const_mul C).mono'
    (((continuous_norm.pow k).aestronglyMeasurable).mul
      (aestronglyMeasurable_opSymbol_fourier hσ f).norm) (Eventually.of_forall fun ξ => ?_)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [norm_mul, norm_pow, norm_norm, norm_norm]
  calc ‖ξ‖ ^ k * ‖σ ξ (𝓕 f ξ)‖ ≤ ‖ξ‖ ^ k * (C * ‖𝓕 f ξ‖) := by
        gcongr; exact (σ ξ).le_of_opNorm_le (hC ξ) _
    _ = C * (‖ξ‖ ^ k * ‖𝓕 f ξ‖) := by ring

theorem integrable_opSymbol_fourier (hσ : IsL2Symbol σ) (f : 𝓢(𝔼, F)) :
    Integrable (fun ξ => σ ξ (𝓕 f ξ)) := by
  refine (integrable_norm_iff (aestronglyMeasurable_opSymbol_fourier hσ f)).1 ?_
  simpa using integrable_pow_mul_opSymbol_fourier hσ f 0

theorem memLp_opSymbol_fourier (hσ : IsL2Symbol σ) (f : 𝓢(𝔼, F)) :
    MemLp (fun ξ => σ ξ (𝓕 f ξ)) 2 volume := by
  refine (memLp_opSymbol_apply hσ ((𝓕 f).toLp 2)).ae_eq ?_
  filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ]

/-- **The `L²` class of `T_σ f`**, `f` Schwartz, has the representative `𝓕⁻(σ 𝓕f)`. -/
theorem coeFn_opFourierMultiplierL2_schwartz [CompleteSpace F] (hσ : IsL2Symbol σ) (f : 𝓢(𝔼, F)) :
    (opFourierMultiplierL2 σ (f.toLp 2) : 𝔼 → F) =ᵐ[volume] 𝓕⁻ (fun ξ => σ ξ (𝓕 f ξ)) := by
  have h : opSymbolMulL2 σ (𝓕 (f.toLp 2 : L2)) = (memLp_opSymbol_fourier hσ f).toLp _ := by
    refine Lp.ext ?_
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [coeFn_opSymbolMulL2 hσ ((𝓕 f).toLp 2), (𝓕 f).coeFn_toLp 2 volume,
      (memLp_opSymbol_fourier hσ f).coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3]
  rw [opFourierMultiplierL2_apply, h]
  exact coeFn_fourierInv_toLp_ae_eq (integrable_opSymbol_fourier hσ f) _

/-- **`𝓕⁻g` is `C^N`** when `|ξ|ᵏ g` is integrable for `k ≤ N`. -/
theorem contDiff_fourierInv_of_integrable_pow {g : 𝔼 → F} {N : ℕ∞}
    (hg : ∀ k : ℕ, k ≤ N → Integrable (fun ξ => ‖ξ‖ ^ k * ‖g ξ‖)) : ContDiff ℝ N (𝓕⁻ g) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine Real.contDiff_fourier fun k hk => ?_
  simpa using (hg k hk).comp_neg

/-- **The derivative of `𝓕⁻g`** in the direction `v` is `𝓕⁻(2πi⟨ξ, v⟩ g)`. -/
theorem fderiv_fourierInv_apply {g : 𝔼 → F} (hg0 : Integrable g)
    (hg1 : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖)) (x v : 𝔼) :
    fderiv ℝ (𝓕⁻ g) x v =
      𝓕⁻ (fun ξ => ((2 * Real.pi * ⟪ξ, v⟫ : ℝ) * Complex.I) • g ξ) x := by
  set h : 𝔼 → F := fun ξ => g (-ξ)
  have h0 : Integrable h := hg0.comp_neg
  have h1 : Integrable (fun ξ => ‖ξ‖ * ‖h ξ‖) := by simpa [h] using hg1.comp_neg
  have hS : Integrable (fun ξ => VectorFourier.fourierSMulRight (innerSL ℝ) h ξ) := by
    refine (h1.const_mul (2 * Real.pi * ‖innerSL ℝ (E := 𝔼)‖)).mono'
      h0.aestronglyMeasurable.fourierSMulRight (Eventually.of_forall fun ξ => ?_)
    calc _ ≤ 2 * Real.pi * ‖innerSL ℝ (E := 𝔼)‖ * ‖ξ‖ * ‖h ξ‖ :=
          VectorFourier.norm_fourierSMulRight_le _ _ _
      _ = _ := by ring
  rw [Real.fourierInv_eq_fourier_comp_neg, Real.fderiv_fourier h0 h1,
    Real.fourier_continuousLinearMap_apply hS, Real.fourierInv_eq_fourier_comp_neg]
  refine congrArg (fun φ : 𝔼 → F => 𝓕 φ x) (funext fun ξ => ?_)
  simp only [VectorFourier.fourierSMulRight_apply, h, inner_neg_left]
  rw [innerSL_apply_apply, ← Complex.coe_smul ⟪ξ, v⟫, smul_smul]
  congr 1
  push_cast
  ring

/-- **`L¹ ∩ L²`**: for `g` integrable and square integrable, `𝓕⁻g ∈ L²` and its `L²` Fourier
transform is `g`. -/
theorem exists_memLp_fourierInv [CompleteSpace F] {g : 𝔼 → F} (hg1 : Integrable g) (hg2 : MemLp g 2 volume) :
    ∃ h : MemLp (𝓕⁻ g) 2 volume, ((𝓕 h.toLp : L2) : 𝔼 → F) =ᵐ[volume] g := by
  have hae := coeFn_fourierInv_toLp_ae_eq hg1 hg2
  refine ⟨(Lp.memLp (𝓕⁻ (hg2.toLp g) : L2)).ae_eq hae, ?_⟩
  have he : (((Lp.memLp (𝓕⁻ (hg2.toLp g) : L2)).ae_eq hae).toLp (𝓕⁻ g) : L2) =
      𝓕⁻ (hg2.toLp g) := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (𝓕⁻ (hg2.toLp g) : L2)).ae_eq hae), hae]
      with x h1 h2
    rw [h1, h2]
  rw [he, fourier_fourierInv_eq]
  exact hg2.coeFn_toLp

end ClassicalAnalysis
