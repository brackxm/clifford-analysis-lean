/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.HyperplaneRadonKernels

/-!
# The spectrum of a plane wave under a linear change of variables

[BDKD10, §4, Example, (122), (125)]: for an invertible linear map `G` of a finite-dimensional real
inner product space `V` (the metric tensor of the anisotropic setting) and the plane wave
`f(x) = e^{2πi⟨a, x⟩}`:

* `integral_comp_continuousLinearEquiv` — **the linear change of variables**
  `∫ g(Gy) dy = |det G|⁻¹ ∫ g`, so the pull-back of a distribution `S` by `y ↦ Gy` is
  `ψ ↦ |det G|⁻¹ S(ψ ∘ G⁻¹)` (`integral_comp_continuousLinearEquiv_mul` for a function `S = s`);
* `fourier_planeWave_comp_symm` — **(122)**: `F[f](Gy) = δ(Gy − a)`: the pull-back of
  `F[f] = δ_a` pairs with `ψ` as `|det G|⁻¹ψ(G⁻¹a)`, the pairing of `δ(Gy − a)`;
* `integral_cexp_inner_comp_sub` — **(125)**: the change of variables `y′ = Gy` in
  `∫ e^{2πi⟨x, Gy⟩} h(Gy − a) dy = |det G|⁻¹ ∫ e^{2πi⟨x, y′⟩} h(y′ − a) dy′`, and the arithmetic of the
  value at `h = δ`; the evaluation at `δ` itself is not formal (`e^{2πi⟨x, G·⟩}` is not Schwartz).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped FourierTransform SchwartzMap InnerProductSpace

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The linear change of variables** `∫ g(Gy) dy = |det G|⁻¹ ∫ g(y) dy`. -/
theorem integral_comp_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : V ≃L[ℝ] V) (g : V → F) :
    ∫ y, g (G y) = |LinearMap.det (G : V →ₗ[ℝ] V)|⁻¹ • ∫ y, g y := by
  have hdet : LinearMap.det (G : V →ₗ[ℝ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' G.toLinearEquiv).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V) hdet
  have h := G.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [show (⇑G : V → V) = ⇑(G : V →ₗ[ℝ] V) from rfl, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h
  exact h.symm

/-- The pull-back by `y ↦ Gy` of a function: `∫ s(Gy)ψ(y) dy = |det G|⁻¹ ∫ s(y)ψ(G⁻¹y) dy`. -/
theorem integral_comp_continuousLinearEquiv_mul (G : V ≃L[ℝ] V) (s ψ : V → ℂ) :
    ∫ y, s (G y) * ψ y = |LinearMap.det (G : V →ₗ[ℝ] V)|⁻¹ • ∫ y, s y * ψ (G.symm y) := by
  rw [← integral_comp_continuousLinearEquiv G]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- **[BDKD10, (122)]**: `F[f](Gy) = δ(Gy − a)` for the plane wave `f = e^{2πi⟨a, x⟩}`: the
pull-back `ψ ↦ |det G|⁻¹ F[f](ψ ∘ G⁻¹)` of `F[f]` is `ψ ↦ |det G|⁻¹ ψ(G⁻¹a)`. -/
theorem fourier_planeWave_comp_symm {a : V} {T : 𝓢'(V, ℂ)}
    (hT : IsFunctionDist T fun x => Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I))
    (G : V ≃L[ℝ] V) (ψ : 𝓢(V, ℂ)) :
    (|LinearMap.det (G : V →ₗ[ℝ] V)|⁻¹ : ℝ) • 𝓕 T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ G.symm ψ) =
      (|LinearMap.det (G : V →ₗ[ℝ] V)|⁻¹ : ℝ) • ψ (G.symm a) := by
  rw [fourier_eq_delta_of_isFunctionDist_exp hT, TemperedDistribution.delta_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]

/-- **[BDKD10, (125)]**: the change of variables `y′ = Gy` in
`∫ e^{2πi⟨x, Gy⟩} h(Gy − a) dy = |det G|⁻¹ ∫ e^{2πi⟨x, y′⟩} h(y′ − a) dy′`, and the arithmetic
`|det G|⁻¹ e^{2πi⟨x, G(G⁻¹a)⟩} = |det G|⁻¹ e^{2πi⟨a, x⟩}` of the value at `δ` (not itself formal). -/
theorem integral_cexp_inner_comp_sub (G : V ≃L[ℝ] V) (a x : V) :
    (∀ h : V → ℂ, ∫ y, Complex.exp (↑(2 * Real.pi * ⟪x, G y⟫_ℝ) * Complex.I) * h (G y - a) =
      |LinearMap.det (G : V →ₗ[ℝ] V)|⁻¹ • ∫ y, Complex.exp (↑(2 * Real.pi * ⟪x, y⟫_ℝ) * Complex.I) *
        h (y - a)) ∧
    (|LinearMap.det (G : V →ₗ[ℝ] V)|⁻¹ : ℝ) •
        Complex.exp (↑(2 * Real.pi * ⟪x, G (G.symm a)⟫_ℝ) * Complex.I) =
      (|LinearMap.det (G : V →ₗ[ℝ] V)|⁻¹ : ℝ) • Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) :=
  ⟨fun h => integral_comp_continuousLinearEquiv G
      (fun y => Complex.exp (↑(2 * Real.pi * ⟪x, y⟫_ℝ) * Complex.I) * h (y - a)),
    by rw [ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]⟩

end ClassicalAnalysis
