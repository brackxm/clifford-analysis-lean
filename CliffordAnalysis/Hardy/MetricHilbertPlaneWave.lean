/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MetricHilbertL2
public import CliffordAnalysis.Hardy.MetricKernelForms
public import ClassicalAnalysis.Fourier.FourierMultiplierPlaneWave

/-!
# The anisotropic Hilbert transform of a plane wave

[BDKD07b, conference version, §4]: the plane wave `f(x̲) = e^{2πi⟨a, x̲⟩}` is a tempered
distribution outside `L²`; the anisotropic Hilbert transform `𝓗_g = ∑ₖ (−√det G̃ ē⁰ e_{k+1}) ⊗ Rₖ`
(`metricHilbertL2`) acts on it by its transpose `−𝓗_g` against the test functions `φ` whose
Fourier transform has compact support off the origin. Here:

* `metricSq_inv_mulVec` — `|G⁻¹a|_G = (aᵀG⁻¹a)^{1/2}`;
* `metricHilbert_planeWave` — **`𝓗_g[f] = i ē⁰ √(det G̃/det G) (G⁻¹a)/|G⁻¹a| f`**, as
  `⟨𝓗_g f, φ⟩ = ⟨i ē⁰ √(det G̃/det G) (G⁻¹a)/|G⁻¹a| f, φ⟩` in `ℂ ⊗ Cl_{0,m+1}`;
* `not_forall_metricHilbert_planeWave_printed` — the printed factor `√(det G̃/(det G)³)` fails for
  `G̃ = 4·𝟏`: the inverse anisotropic Fourier transform carries the factor `det G`, which the source
  drops;
* `not_forall_metricHilbertKernel_blockMetric_printed` — [BDKD07b, conference version, §5]: the
  printed `g₀₀ − uᵀG⁻¹u = c/det G` for the Hilbert kernel `c (2/a_{m+1}) Pv x̲̄/|x̲|^{m+1}` fails;
  it is `c²/det G` (`metricHilbertKernel_blockMetric`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis MeasureTheory Real
open scoped ComplexInnerProductSpace InnerProductSpace TensorProduct ContDiff FourierTransform SchwartzMap

namespace CliffordAnalysis

variable {m : ℕ}

/-- **`|G⁻¹a|²_G = aᵀG⁻¹a`** [BDKD07b, conference version, §4]. -/
theorem metricSq_inv_mulVec {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (a : Fin m → ℝ) :
    metricSq G (G⁻¹ *ᵥ a) = metricSq G⁻¹ a := by
  have hU : IsUnit G.det := hG.isUnit.map Matrix.detMonoidHom
  rw [metricSq, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec, metricSq, dotProduct_comm]

/-- **The anisotropic Hilbert transform of a plane wave** [BDKD07b, conference version, §4]:
for `f(x̲) = e^{2πi⟨a, x̲⟩}`, `𝓗_g[f] = i ē⁰ √(det G̃/det G) (G⁻¹a)/|G⁻¹a| f`, as distributions:
`−∑ₖ ⟨f, Rₖφ⟩ ⊗ aₖ = (i⟨f, φ⟩) ⊗ ē⁰ √(det G̃/det G) (G⁻¹a)/|G⁻¹a|`, `aₖ = −√det G̃ ē⁰ e_{k+1}`,
for every Schwartz `φ` whose Fourier transform has compact support off the origin. -/
theorem metricHilbert_planeWave {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (a : EuclideanSpace ℝ (Fin m)) {φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hφ0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) :
    -∑ k : Fin m, (∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) *
        (metricRieszL2 (spatialBlock Gt) k (φ.toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ) x) ⊗ₜ[ℝ]
          metricHilbertCoeff Gt k =
      (Complex.I * ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x) ⊗ₜ[ℝ]
        ((√(Gt.det / (spatialBlock Gt).det) /
            √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp))) •
          (cliffordConj (metricDualBasis Gt 0) *
            metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp)))) := by
  have hGs := posDef_spatialBlock hG
  simp only [integral_planeWave_mul_metricRieszL2 hGs _ a hφc hφ0]
  set J := ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x
  rw [metricVector_cons_zero, Finset.mul_sum, Finset.smul_sum, TensorProduct.tmul_sum,
    ← Finset.sum_neg_distrib, metricSq_inv_mulVec hGs, Real.sqrt_div' _ hGs.det_pos.le]
  refine Finset.sum_congr rfl fun k _ => ?_
  set r : ℝ := ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp) k /
    (√(spatialBlock Gt).det * √(metricSq (spatialBlock Gt)⁻¹ a.ofLp))
  have hτ : -metricRieszSymbol (spatialBlock Gt) k a * J = r • (Complex.I * J) := by
    rw [metricRieszSymbol, Complex.real_smul]
    ring
  rw [hτ, TensorProduct.smul_tmul, ← TensorProduct.tmul_neg, metricHilbertCoeff, mul_smul_comm,
    smul_smul, smul_smul]
  congr 1
  rw [← neg_smul]
  congr 1
  simp only [r]
  ring

/-- **The printed `𝓗_g[f] = i ē⁰ √(det G̃/(det G)³) (G⁻¹a)/|G⁻¹a| f` fails** [BDKD07b, conference
version, §4]: for `G̃ = 4·𝟏` the factor is `√(det G̃/det G)` (`metricHilbert_planeWave`), the
source's inverse anisotropic Fourier transform lacking the factor `det G`. -/
theorem not_forall_metricHilbert_planeWave_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (a : EuclideanSpace ℝ (Fin (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) →
        (0 : EuclideanSpace ℝ (Fin (m + 1))) ∉
          tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) →
        -∑ k : Fin (m + 1), (∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) *
            (metricRieszL2 (spatialBlock Gt) k (φ.toLp 2) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) ⊗ₜ[ℝ] metricHilbertCoeff Gt k =
          (Complex.I * ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x) ⊗ₜ[ℝ]
            ((√(Gt.det / (spatialBlock Gt).det ^ 3) /
                √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp))) •
              (cliffordConj (metricDualBasis Gt 0) *
                metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp)))) := by
  intro h
  set E := EuclideanSpace ℝ (Fin (m + 1))
  set Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ := (4 : ℝ) • 1
  have hG : Gt.PosDef := posDef_four_smul_one
  have hGs := posDef_spatialBlock hG
  set a : E := EuclideanSpace.single 0 1
  have ha : ‖a‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  let b : ContDiffBump (-a) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hbc : HasCompactSupport fun ξ => (b ξ : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hbs : ContDiff ℝ ∞ fun ξ => (b ξ : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  set ψ : 𝓢(E, ℂ) := hbc.toSchwartzMap hbs
  have hψ : ∀ ξ, ψ ξ = (b ξ : ℂ) := fun ξ => rfl
  set φ : 𝓢(E, ℂ) := 𝓕⁻ ψ
  have hFφ : 𝓕 φ = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(E, ℂ)) := by
    rw [hFφ]
    exact hbc
  have hφ0 : (0 : E) ∉ tsupport ⇑(𝓕 φ : 𝓢(E, ℂ)) := by
    rw [hFφ]
    intro h0
    have h1 := tsupport_comp_subset Complex.ofReal_zero b h0
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_eq_norm, zero_sub, neg_neg, ha] at h1
    norm_num [b] at h1
  have hJ : (∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x) = 1 := by
    rw [show (∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x) = 𝓕⁻ (⇑φ) a by
        rw [Real.fourierInv_eq']
        congr 1
        funext x
        rw [smul_eq_mul, real_inner_comm],
      Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe, hFφ, hψ,
      b.one_of_mem_closedBall (by simp [b])]
    simp
  have h1 := (h Gt hG a φ hφc hφ0).symm.trans (metricHilbert_planeWave hG a hφc hφ0)
  rw [hJ, mul_one] at h1
  set v := cliffordConj (metricDualBasis Gt 0) *
    metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp))
  set q := √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp))
  set L : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (m + 1 + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1 + 1) :=
    TensorProduct.lift ((LinearMap.lsmul ℝ _).comp Complex.imLm)
  have h2 := congrArg L h1
  simp only [L, TensorProduct.lift.tmul, LinearMap.comp_apply, Complex.imLm_coe, Complex.I_im,
    LinearMap.lsmul_apply, one_smul] at h2
  have hw0 : (spatialBlock Gt)⁻¹ *ᵥ a.ofLp ≠ 0 := by
    intro h0
    have hU : IsUnit (spatialBlock Gt).det := hGs.isUnit.map Matrix.detMonoidHom
    have := congrArg (fun w => spatialBlock Gt *ᵥ w) h0
    simp only [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec, mulVec_zero] at this
    have h3 := congrFun this 0
    simp [a] at h3
  have hq : 0 < q := Real.sqrt_pos.2 (metricSq_pos hGs hw0)
  have hv : v ≠ 0 := by
    intro hv
    have h3 := congrArg (fun x => metricDualBasis Gt 0 * x) hv
    simp only [v, ← mul_assoc, metricDualBasis_mul_cliffordConj hG, mul_zero,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h3
    refine metricVector_ne_zero hG ?_ ((smul_eq_zero.1 h3).resolve_left hG.inv.diag_pos.ne')
    intro h4
    exact hw0 (funext fun k => by simpa using congrFun h4 k.succ)
  have h4 := sub_eq_zero.2 h2
  rw [← sub_smul, smul_eq_zero] at h4
  rcases h4 with h4 | h4
  · have hd : 1 < (spatialBlock Gt).det := by
      have : spatialBlock Gt = (4 : ℝ) • 1 := by
        ext i j
        simp [Gt, spatialBlock, Matrix.one_apply]
      rw [this, det_smul, det_one, mul_one, Fintype.card_fin]
      exact one_lt_pow₀ (by norm_num) (by omega)
    have hD : 0 < Gt.det := hG.det_pos
    rw [sub_eq_zero, div_left_inj₀ hq.ne'] at h4
    have h5 := congrArg (· ^ 2) h4
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h5
    have hd0 : 0 < (spatialBlock Gt).det := by linarith
    field_simp at h5
    nlinarith
  · exact hv h4

/-- **The printed `g₀₀ − uᵀG⁻¹u = c/det G` fails** [BDKD07b, conference version, §5]: for
`G = 𝟏`, `c = 4`, `(g₀₀, u) = (4, 0)` satisfy it; the kernel is `2 (2/a_{m+2}) x̲̄/|x̲|^{m+2}`
(`metricHilbertKernel_blockMetric`, factor `√det G̃ = 2`), not `4 (2/a_{m+2}) x̲̄/|x̲|^{m+2}`. -/
theorem not_forall_metricHilbertKernel_blockMetric_printed :
    ¬ ∀ G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, G.PosDef → ∀ c : ℝ, 0 < c →
      ∀ (g₀₀ : ℝ) (u : Fin (m + 1) → ℝ), g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) = c / G.det →
        ∀ z : EuclideanPoint (m + 1),
          metricHilbertKernel (blockMetric g₀₀ u G) z = c • ((2 / sphereArea (m + 1 + 1) *
            metricSq G z ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) •
              cliffordConj (metricVector (blockMetric g₀₀ u G) (Fin.cons 0 z))) := by
  intro h
  have hc : (4 : ℝ) - 0 ⬝ᵥ ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)⁻¹ *ᵥ 0) =
      2 ^ 2 / (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det := by norm_num
  obtain ⟨hP, -, -, hK⟩ := metricHilbertKernel_blockMetric PosDef.one two_pos hc
  have h1 := h 1 PosDef.one 4 (by norm_num) 4 0 (by norm_num) (Pi.single 0 1)
  rw [hK] at h1
  have h2 := sub_eq_zero.2 h1
  rw [← sub_smul, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · norm_num at h2
  · rw [smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · have hs := sphereArea_pos (n := m + 1 + 1) (by omega)
      have h1' : metricSq (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Pi.single 0 1) = 1 := by
        simp [metricSq, dotProduct, Pi.single_apply]
      rw [h1', Real.one_rpow, mul_one] at h2
      exact (div_pos two_pos hs).ne' h2
    · rw [cliffordConj_metricVector, neg_eq_zero] at h2
      refine metricVector_ne_zero hP (fun h3 => ?_) h2
      have := congrFun h3 (Fin.succ 0)
      simp at this

end CliffordAnalysis
