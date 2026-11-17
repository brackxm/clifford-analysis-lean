/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MetricPlemelj

/-!
# The anisotropic Hilbert transform

[BDKD07b, §§4–5], for `𝓗_g[f] = ē⁰ H_g ∗ f` (`metricHilbertTransform`):

* `metricHilbertTransform_comp_sub` — **(P1)** translation invariance;
  `metricHilbertTransform_comp_smul` — **(P2)** dilation invariance, and
  `metricHilbertKernel_smul`, `metricHilbertPairing_comp_smul` — `H_g` is homogeneous of degree
  `−m`, pointwise and as a distribution;
* `metricFourier_eq` — `F_g[f](x̲) = F[f](Gx̲)`;
* `metricHilbertKernel_blockMetric` — **[BDKD07b, §5]**: a Hilbert kernel
  `c (2/a_{m+1}) Pv x̲̄/|x̲|^{m+1}`
  is that of every `G̃ = (g₀₀, uᵀ; u, G)` with `g₀₀ − uᵀG⁻¹u = c²/det G`, not one metric.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis Filter Topology MeasureTheory Set

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (m + 1)

/-! ## (P1) and (P2) -/

/-- **(P1)** `𝓗_g[f(· − t)](x̲) = 𝓗_g[f](x̲ − t)` [BDKD07b, §4]. -/
theorem metricHilbertTransform_comp_sub (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) (s x : EuclideanPoint m) :
    metricHilbertTransform Gt (fun y => f (y - s)) x = metricHilbertTransform Gt f (x - s) := by
  simp only [metricHilbertTransform, metricHilbertConv, sub_right_comm]

/-- **`H_g` is homogeneous of degree `−m`**: `H_g(a x̲) = a^{−m} H_g(x̲)`, `a > 0`. -/
theorem metricHilbertKernel_smul (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {a : ℝ}
    (ha : 0 < a) (z : EuclideanPoint m) (hG : Gt.PosDef) :
    metricHilbertKernel Gt (a • z) = (a ^ m)⁻¹ • metricHilbertKernel Gt z := by
  have hc : (Fin.cons 0 (a • z) : EuclideanPoint (m + 1)) = a • Fin.cons 0 z := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  rw [metricHilbertKernel, metricHilbertKernel, hc, metricSq_smul, metricVector_smul, map_smul,
    sq_mul_rpow_neg ha.ne' (metricSq_nonneg hG _), abs_of_pos ha]
  simp only [smul_smul]
  congr 1
  rw [pow_succ]
  field_simp

theorem smul_mem_metricOuter {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {a : ℝ} (ha : 0 < a)
    (ε : ℝ) (z : EuclideanPoint m) :
    a • z ∈ metricOuter Gt (a * ε) ↔ z ∈ metricOuter Gt ε := by
  simp only [metricOuter, Set.mem_ofPred_eq, metricSq_smul, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le]
  exact mul_lt_mul_iff_of_pos_left ha

theorem tendsto_mul_nhdsGT {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε => mul_pos ha hε⟩
  exact ((continuous_const.mul continuous_id : Continuous fun ε : ℝ => a * ε).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds

/-- **(P2)** `H_g ∗ f(a ·)(x̲) = (H_g ∗ f)(a x̲)`, `a > 0`. -/
theorem metricHilbertConv_comp_smul {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) {a : ℝ}
    (ha : 0 < a) (x : EuclideanPoint m) :
    metricHilbertConv Gt (fun y => f (a • y)) x = metricHilbertConv Gt f (a • x) := by
  have ham : (a ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha.ne')
  have key : ∀ ε, (∫ z in metricOuter Gt ε, 𝔈 (metricHilbertKernel Gt z * f (a • (x - z)))) =
      ∫ v in metricOuter Gt (a * ε), 𝔈 (metricHilbertKernel Gt v * f (a • x - v)) := by
    intro ε
    have hmeas : ∀ δ, MeasurableSet (metricOuter Gt δ) := fun δ =>
      measurableSet_lt measurable_const (continuous_metricSq _).measurable.sqrt
    set F := (metricOuter Gt (a * ε)).indicator
      (fun v => 𝔈 (metricHilbertKernel Gt v * f (a • x - v)))
    have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure (EuclideanPoint m)) F a
    rw [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos ha] at h
    have hpt : (fun z => F (a • z)) = (metricOuter Gt ε).indicator
        (fun z => (a ^ m)⁻¹ • 𝔈 (metricHilbertKernel Gt z * f (a • (x - z)))) := by
      funext z
      simp only [F]
      by_cases hz : z ∈ metricOuter Gt ε
      · rw [Set.indicator_of_mem ((smul_mem_metricOuter ha ε z).2 hz), Set.indicator_of_mem hz,
          metricHilbertKernel_smul Gt ha z hG, smul_mul_assoc, map_smul, smul_sub]
      · rw [Set.indicator_of_notMem (fun h => hz ((smul_mem_metricOuter ha ε z).1 h)),
          Set.indicator_of_notMem hz]
    rw [hpt, integral_indicator (hmeas ε), integral_smul, integral_indicator (hmeas _)] at h
    exact smul_right_injective _ ham h
  have hlim := ((tendsto_metricHilbertConv hG hf hfc (a • x)).1.comp (tendsto_mul_nhdsGT ha))
  rw [metricHilbertConv, show (fun ε => ∫ z in metricOuter Gt ε,
      𝔈 (metricHilbertKernel Gt z * f (a • (x - z)))) = _ from funext key]
  simp only [Function.comp_def] at hlim
  rw [hlim.limUnder_eq, LinearEquiv.symm_apply_apply]

/-- **(P2)** `𝓗_g[f(a ·)](x̲) = 𝓗_g[f](a x̲)` [BDKD07b, §4], `a > 0`. -/
theorem metricHilbertTransform_comp_smul {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) {a : ℝ}
    (ha : 0 < a) (x : EuclideanPoint m) :
    metricHilbertTransform Gt (fun y => f (a • y)) x = metricHilbertTransform Gt f (a • x) := by
  rw [metricHilbertTransform, metricHilbertTransform, metricHilbertConv_comp_smul hG hf hfc ha]

/-- **`H_g` is a homogeneous distribution of degree `−m`** [BDKD07b, §4]:
`⟨H_g, φ(·/a)⟩ = a^{−m+m} ⟨H_g, φ⟩`, `a > 0`. -/
theorem metricHilbertPairing_comp_smul {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {a : ℝ} (ha : 0 < a) :
    metricHilbertPairing Gt (fun z => φ (a⁻¹ • z)) = metricHilbertPairing Gt φ := by
  have ham : (a ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha.ne')
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  have key : ∀ ε, (∫ z in metricOuter Gt ε, φ (a⁻¹ • z) • 𝔈 (metricHilbertKernel Gt z)) =
      ∫ v in metricOuter Gt (a⁻¹ * ε), φ v • 𝔈 (metricHilbertKernel Gt v) := by
    intro ε
    have hmeas : ∀ δ, MeasurableSet (metricOuter Gt δ) := fun δ =>
      measurableSet_lt measurable_const (continuous_metricSq _).measurable.sqrt
    set F := (metricOuter Gt ε).indicator (fun z => φ (a⁻¹ • z) • 𝔈 (metricHilbertKernel Gt z))
    have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure (EuclideanPoint m)) F a
    rw [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos ha] at h
    have hpt : (fun v => F (a • v)) = (metricOuter Gt (a⁻¹ * ε)).indicator
        (fun v => (a ^ m)⁻¹ • (φ v • 𝔈 (metricHilbertKernel Gt v))) := by
      funext v
      have hmem : a • v ∈ metricOuter Gt ε ↔ v ∈ metricOuter Gt (a⁻¹ * ε) := by
        rw [← smul_mem_metricOuter ha (a⁻¹ * ε) v, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      simp only [F]
      by_cases hv : v ∈ metricOuter Gt (a⁻¹ * ε)
      · rw [Set.indicator_of_mem (hmem.2 hv), Set.indicator_of_mem hv, smul_smul,
          inv_mul_cancel₀ ha.ne', one_smul, metricHilbertKernel_smul Gt ha v hG, map_smul,
          smul_comm]
      · rw [Set.indicator_of_notMem (fun h => hv (hmem.1 h)), Set.indicator_of_notMem hv]
    rw [hpt, integral_indicator (hmeas _), integral_smul, integral_indicator (hmeas ε)] at h
    exact (smul_right_injective _ ham h).symm
  have hlim := ((tendsto_metricHilbertPairing hG hφ hc).1.comp (tendsto_mul_nhdsGT hai))
  rw [metricHilbertPairing, show (fun ε => ∫ z in metricOuter Gt ε,
      φ (a⁻¹ • z) • 𝔈 (metricHilbertKernel Gt z)) = _ from funext key]
  simp only [Function.comp_def] at hlim
  rw [hlim.limUnder_eq, LinearEquiv.symm_apply_apply]

/-! ## The Fourier transform in the metric setting -/

/-- **The Fourier transform** `F[f](x̲) = ∫ exp(−2πi x̲ᵀy̲) f(y̲) dV(y̲)`. -/
def euclidFourier (f : EuclideanPoint m → ℂ) (x : EuclideanPoint m) : ℂ :=
  ∫ y, Complex.exp (-(2 * Real.pi * Complex.I * ((x ⬝ᵥ y : ℝ) : ℂ))) * f y

/-- **The anisotropic Fourier transform** `F_g[f](x̲) = ∫ exp(−2πi ⟨x̲, y̲⟩_g) f(y̲) dV(y̲)`,
`⟨x̲, y̲⟩_g = x̲ᵀGy̲`. -/
def metricFourier (G : Matrix (Fin m) (Fin m) ℝ) (f : EuclideanPoint m → ℂ) (x : EuclideanPoint m) :
    ℂ :=
  ∫ y, Complex.exp (-(2 * Real.pi * Complex.I * ((x ⬝ᵥ (G *ᵥ y) : ℝ) : ℂ))) * f y

/-- **`F_g[f](x̲) = F[f](Gx̲)`** [BDKD07b, §4], `G` being symmetric. -/
theorem metricFourier_eq {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian)
    (f : EuclideanPoint m → ℂ) (x : EuclideanPoint m) :
    metricFourier G f x = euclidFourier f (G *ᵥ x) := by
  simp only [metricFourier, euclidFourier]
  congr 1
  funext y
  rw [dotProduct_mulVec, show x ᵥ* G = G *ᵥ x by
    rw [← mulVec_transpose, hG.isSymm.eq]]

/-! ## The concluding remark -/

/-- **A Hilbert kernel does not determine the mother metric** [BDKD07b, §5]: for `G` positive
definite, `c > 0` and any `(g₀₀, u)` with `g₀₀ − uᵀG⁻¹u = c²/det G`, the metric
`G̃ = (g₀₀, uᵀ; u, G)` is positive definite, induces `G`, and its Hilbert kernel is
`c (2/a_{m+1}) x̲̄/|x̲|^{m+1}`, `√det G̃ = c`. -/
theorem metricHilbertKernel_blockMetric {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {c : ℝ}
    (hc : 0 < c) {g₀₀ : ℝ} {u : Fin m → ℝ} (h : g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) = c ^ 2 / G.det) :
    (blockMetric g₀₀ u G).PosDef ∧ √(blockMetric g₀₀ u G).det = c ∧
      spatialBlock (blockMetric g₀₀ u G) = G ∧ ∀ z : EuclideanPoint m,
        metricHilbertKernel (blockMetric g₀₀ u G) z = c • ((2 / sphereArea (m + 1) *
          metricSq G z ^ (-((m : ℝ) + 1) / 2)) •
            cliffordConj (metricVector (blockMetric g₀₀ u G) (Fin.cons 0 z))) := by
  obtain ⟨hP, hdet⟩ := posDef_blockMetric_det hG (pow_pos hc 2) h
  have hs : √(blockMetric g₀₀ u G).det = c := by rw [hdet, Real.sqrt_sq hc.le]
  refine ⟨hP, hs, spatialBlock_blockMetric _ _ _, fun z => ?_⟩
  rw [metricHilbertKernel, hs, metricSq_cons_zero hP, spatialBlock_blockMetric]

end CliffordAnalysis
