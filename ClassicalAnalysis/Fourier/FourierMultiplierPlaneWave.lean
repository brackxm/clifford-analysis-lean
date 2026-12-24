/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.MetricRieszL2
public import ClassicalAnalysis.Fourier.HyperplaneRadonKernels

/-!
# Fourier multipliers on a plane wave

A Fourier multiplier `T_σ` on `L²` (`fourierMultiplierL2`) acts on the plane wave
`f(x) = e^{2πi⟨a, x⟩}`, a tempered distribution outside `L²`, by its transpose: for every Schwartz
function `φ` whose Fourier transform has compact support off the origin,
`∫ f T_σφ = σ(−a) ∫ f φ` (`integral_planeWave_mul_fourierMultiplierL2`), `σ` bounded and smooth off
the origin; so `T_σ f = σ(a) f` for `σ` odd. The metric Riesz transforms of [BDKD07b, §4] have odd
symbols smooth off the origin, hence
`integral_planeWave_mul_metricRieszL2`, the step of the conference version's example (§4).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real
open scoped FourierTransform InnerProductSpace SchwartzMap ContDiff

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **A Fourier multiplier on a plane wave**: `∫ e^{2πi⟨a, x⟩} T_σφ(x) dx =
σ(−a) ∫ e^{2πi⟨a, x⟩} φ(x) dx` for `σ` bounded, measurable and smooth off the origin, and `φ`
Schwartz with `F[φ]` of compact support off the origin. -/
theorem integral_planeWave_mul_fourierMultiplierL2 {σ : V → ℂ} (hσm : Measurable σ) {C : ℝ}
    (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ) (a : V) {φ : 𝓢(V, ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(V, ℂ))) (hφ0 : (0 : V) ∉ tsupport ⇑(𝓕 φ : 𝓢(V, ℂ))) :
    ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) *
        (fourierMultiplierL2 σ (φ.toLp 2) : V → ℂ) x =
      σ (-a) * ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x := by
  obtain ⟨h, hh⟩ := exists_schwartz_mul_fourier hσ ((𝓕 φ).smooth ⊤) hφc hφ0
  have hM : symbolMulL2 σ ((𝓕 φ).toLp 2) = h.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_symbolMulL2 hσm hC ((𝓕 φ).toLp 2), SchwartzMap.coeFn_toLp (𝓕 φ) 2,
      SchwartzMap.coeFn_toLp h 2] with ξ h1 h2 h3
    rw [h1, h2, h3, hh]
  have key : fourierMultiplierL2 σ (φ.toLp 2) = (𝓕⁻ h).toLp 2 := by
    rw [fourierMultiplierL2_apply, SchwartzMap.toLp_fourier_eq, hM,
      SchwartzMap.toLp_fourierInv_eq]
  have e1 : ∀ g : V → ℂ, ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * g x = 𝓕⁻ g a :=
    fun g => by
      rw [Real.fourierInv_eq']
      congr 1
      funext x
      rw [smul_eq_mul, real_inner_comm]
  have hae : (fun x => Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) *
      ((𝓕⁻ h).toLp 2 : V → ℂ) x) =ᵐ[volume]
        fun x => Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * (𝓕⁻ h) x := by
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ h) 2] with x hx
    rw [hx]
  rw [key, integral_congr_ae hae, e1, e1, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq, hh]

variable {m : ℕ}

/-- The metric Riesz symbols are odd: `τₖ(−η) = −τₖ(η)`. -/
private theorem metricRieszSymbol_neg (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    (η : EuclideanSpace ℝ (Fin m)) : metricRieszSymbol G k (-η) = -metricRieszSymbol G k η := by
  simp only [metricRieszSymbol, WithLp.ofLp_neg, mulVec_neg, metricSq_neg, Pi.neg_apply, neg_div]
  push_cast
  ring

/-- The metric Riesz symbols are smooth off the origin. -/
private theorem contDiffOn_metricRieszSymbol {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (k : Fin m) :
    ContDiffOn ℝ ∞ (metricRieszSymbol G k) {0}ᶜ := fun η hη => by
  have hc : ∀ i, ContDiff ℝ ∞ fun η : EuclideanSpace ℝ (Fin m) => η.ofLp i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff
  have hq : ContDiff ℝ ∞ fun η : EuclideanSpace ℝ (Fin m) => metricSq G⁻¹ η.ofLp := by
    simp only [metricSq, dotProduct, mulVec]
    fun_prop
  have hl : ContDiff ℝ ∞ fun η : EuclideanSpace ℝ (Fin m) => (G⁻¹ *ᵥ η.ofLp) k := by
    simp only [mulVec, dotProduct]
    fun_prop
  have hη' : η.ofLp ≠ 0 := fun h => hη (by simpa using congrArg (WithLp.toLp 2) h)
  have hpos : 0 < metricSq G⁻¹ η.ofLp := metricSq_pos hG.inv hη'
  have hd : 0 < √G.det := Real.sqrt_pos.2 hG.det_pos
  have hden : ContDiffAt ℝ ∞ (fun η : EuclideanSpace ℝ (Fin m) =>
      √G.det * √(metricSq G⁻¹ η.ofLp)) η :=
    contDiffAt_const.mul (hq.contDiffAt.sqrt hpos.ne')
  have hne : √G.det * √(metricSq G⁻¹ η.ofLp) ≠ 0 :=
    mul_ne_zero hd.ne' (Real.sqrt_pos.2 hpos).ne'
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp η
    (hl.contDiffAt.div hden hne))).contDiffWithinAt

/-- **The metric Riesz transform on a plane wave** [BDKD07b, conference version, §4]:
`∫ e^{2πi⟨a, x⟩} Rₖφ(x) dx = −τₖ(a) ∫ e^{2πi⟨a, x⟩} φ(x) dx`, i.e. `Rₖ f = τₖ(a) f` for the plane
wave `f`. -/
theorem integral_planeWave_mul_metricRieszL2 {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : Fin m) (a : EuclideanSpace ℝ (Fin m)) {φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hφ0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) :
    ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) *
        (metricRieszL2 G k (φ.toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ) x =
      -metricRieszSymbol G k a * ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x := by
  rw [metricRieszL2, integral_planeWave_mul_fourierMultiplierL2 (measurable_metricRieszSymbol G k)
    (norm_metricRieszSymbol_le hG k) (contDiffOn_metricRieszSymbol hG k) a hφc hφ0,
    metricRieszSymbol_neg]

end ClassicalAnalysis
