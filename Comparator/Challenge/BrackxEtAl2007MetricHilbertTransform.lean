/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.MetricHilbertPlaneWave

/-!
# The comparator challenge: [BDKD07b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2007MetricHilbertTransform.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology Matrix

open scoped ContDiff Distributions ComplexInnerProductSpace InnerProductSpace TensorProduct

open scoped SchwartzMap FourierTransform

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDKD07b

/-! ## §2: The Clifford toolbox in a metric dependent setting ([BDKD07b, §2], pp. 447–448) -/

/-- **[BDKD07b, §2], p. 447**: `G` is a metric tensor as well, the restriction of `G̃` to `ℝᵐ`. -/
theorem section_2_spatial_metric {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) : (spatialBlock Gt).PosDef := sorry

/-- **[BDKD07b, §2], p. 447**: the universal Clifford algebra over `(ℝⁿ, G̃)`, its vectors
`x = ∑ eₖxᵏ`. -/
theorem section_2_universal {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x : Fin n → ℝ) :
    metricCliffordEquiv hG (CliffordAlgebra.ι (metricQuadraticForm Gt) x) = metricVector Gt x := sorry

/-- **[BDKD07b, §2], p. 447**: a vector `x` is the Clifford vector `∑ₖ eₖxᵏ`. -/
theorem section_2_vector {n : ℕ} (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    metricVector Gt x = ∑ k, x k • metricBasis Gt k := sorry

/-- **[BDKD07b, §2], p. 447**: `eᵏ = ∑ₗ gᵏˡ eₗ`. -/
theorem section_2_contravariant {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (k : Fin n) : metricDualBasis Gt k = ∑ l, Gt⁻¹ k l • metricBasis Gt l := sorry

/-- **[BDKD07b, §2], p. 447**: `eₗ = ∑ₖ gₗₖ eᵏ`. -/
theorem section_2_covariant {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (l : Fin n) : metricBasis Gt l = ∑ k, Gt l k • metricDualBasis Gt k := sorry

/-- **[BDKD07b, §2], p. 447**: `eⱼeₖ + eₖeⱼ = −2gⱼₖ`. -/
theorem section_2_covariant_relation {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (j k : Fin n) :
    metricBasis Gt j * metricBasis Gt k + metricBasis Gt k * metricBasis Gt j =
      algebraMap ℝ _ (-2 * Gt j k) := sorry

/-- **[BDKD07b, §2], p. 447**: `eʲeᵏ + eᵏeʲ = −2gʲᵏ`. -/
theorem section_2_contravariant_relation {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) (j k : Fin n) :
    metricDualBasis Gt j * metricDualBasis Gt k + metricDualBasis Gt k * metricDualBasis Gt j =
      algebraMap ℝ _ (-2 * Gt⁻¹ j k) := sorry

/-- **[BDKD07b, §2], p. 447**: `eⱼeᵏ + eᵏeⱼ = −2δⱼᵏ`. -/
theorem section_2_mixed_relation {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (j k : Fin n) :
    metricBasis Gt j * metricDualBasis Gt k + metricDualBasis Gt k * metricBasis Gt j =
      algebraMap ℝ _ (-2 * if j = k then 1 else 0) := sorry

/-- **[BDKD07b, §2], p. 447**: the products `e_A` form a basis of `ℝ_{0,n}`. -/
theorem section_2_basis {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (A : Finset (Fin n)) : metricCliffordBasis hG A = metricMonomial Gt A := sorry

/-- **[BDKD07b, §2], p. 447**: `a = ∑_A a_A e_A = ∑ₖ [a]ₖ`. -/
theorem section_2_grades {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (a : EuclideanCliffordAlgebra n) :
    ∑ s, (metricCliffordBasis hG).repr a s • metricMonomial Gt s = a ∧
      ∑ k ∈ Finset.range (n + 1), metricGradePart hG k a = a := sorry

/-- **[BDKD07b, §2, (2)], p. 447**: the multiplication rules replace the scalar product by
`⟨x, y⟩_g = ∑ₖ ∑ₗ gₖₗ xᵏ yˡ`: `xy + yx = −2⟨x, y⟩_g`. -/
theorem equation_2 {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (x y : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt y + metricVector Gt y * metricVector Gt x =
      algebraMap ℝ _ (-2 * metricInner Gt x y) := sorry

/-- **[BDKD07b, §2], p. 447**: for `G̃ = 𝔼`, the traditional Clifford algebra. -/
theorem section_2_euclidean {n : ℕ} :
    metricQuadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) = euclideanQuadraticForm n := sorry

/-- **[BDKD07b, §2, (1)–(2)], p. 447**: for `G̃ = 𝔼`, (2) reduces to (1). -/
theorem equation_1 {n : ℕ} (x y : Fin n → ℝ) :
    metricInner (1 : Matrix (Fin n) (Fin n) ℝ) x y = x ⬝ᵥ y := sorry

/-- **[BDKD07b, §2], p. 448**: for a vector, `x̄ = −x`. -/
theorem section_2_conj {n : ℕ} (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    cliffordConj (metricVector Gt x) = -metricVector Gt x := sorry

/-- **[BDKD07b, §2], p. 448**: the norm comes from (2): `x² = −|x|²_g`. -/
theorem section_2_norm {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (x : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt x = algebraMap ℝ _ (-metricSq Gt x) := sorry

/-- **[BDKD07b, §2], p. 448**: `Δ_g = −∂_g∂_g = ∑ₖ ∑ₗ gᵏˡ ∂ₓₖ ∂ₓₗ`. -/
theorem section_2_laplace {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f) :
    metricDirac Gt (metricDirac Gt f) = fun x => -metricLaplacian Gt f x := sorry

/-- **[BDKD07b, §2], p. 448**: `E_g(x) = (1/a_n) x̄/|x|ⁿ` is `g`-monogenic off the origin. -/
theorem section_2_fundamental_solution_monogenic {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint n} (hx : x ≠ 0) :
    metricDirac Gt (metricFundamentalSolution Gt) x = 0 := sorry

/-- **[BDKD07b, §2], p. 448**, corrected: `E_g` is the fundamental solution of `∂_g` up to the
factor `1/√det G̃`, `∂_g E_g = δ/√det G̃` (the printed `δ` is
`section_2_fundamental_solution_printed`). -/
theorem section_2_fundamental_solution {n : ℕ} (hn : 0 < n) {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) :
    metricDistributionalDirac Gt (cliffordOfFun (metricFundamentalSolution Gt)) =
      (√Gt.det)⁻¹ • cliffordDelta n := sorry

/-- **[BDKD07b, §2], p. 448**, corrected: `F_g(x) = −1/((n − 2)a_n) |x|^{2−n}` has
`Δ_g F_g = δ/√det G̃`, `n ≥ 3` (the printed `δ` is `section_2_laplace_fundamental_printed`). -/
theorem section_2_laplace_fundamental {n : ℕ} (hn : 3 ≤ n) {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∫ x, metricNewtonKernel Gt x * metricLaplacianReal Gt φ x = φ 0 / √Gt.det := sorry

/-- **[BDKD07b, §2], p. 448**: a `g`-monogenic function is `g`-harmonic, and so are its
components. -/
theorem section_2_harmonic {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hU : IsOpen U) (hf2 : ContDiffOn ℝ 2 (cliffordCoordinates f) U)
    (hf : MetricMonogenicOn Gt f U) :
    MetricHarmonicOn Gt f U ∧
      ∀ A, MetricHarmonicOn Gt (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (euclideanCliffordCoordinateEquiv n (f y) A)) U := sorry

/-- **[BDKD07b, §2], p. 448**: `D_g = ē₀ ∂_g = ē₀e⁰∂ₓ₀ + ē₀∂̲_g`. -/
theorem section_2_cauchy_riemann {m : ℕ} (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint (m + 1)) :
    metricCauchyRiemann Gt f x =
      cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * smoothPartial 0 f x +
        cliffordConj (metricBasis Gt 0) * metricSpatialDirac Gt f x := sorry

/-- **[BDKD07b, §2], p. 448**: `C_g(x) = (1/a_{m+1}) x̄e⁰/|x|^{m+1}` is `g`-monogenic off the
origin. -/
theorem section_2_cauchy_kernel_monogenic {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricDirac Gt (metricCauchyKernel Gt) x = 0 := sorry

/-- **[BDKD07b, §2], p. 448**, corrected: `D_g C_g = ē₀e⁰δ/√det G̃` (the printed `ē₀e⁰δ` is
`section_2_cauchy_riemann_kernel_printed`). -/
theorem section_2_cauchy_riemann_kernel {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (φ : 𝓓(euclideanOpens (m + 1), ℝ)) :
    metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ =
      ((√Gt.det)⁻¹ * φ 0) • euclideanCliffordCoordinateEquiv (m + 1)
        (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0) := sorry

/-- **[BDKD07b, §2], p. 448**: `g`-monogenicity may equally be expressed by `D_g`. -/
theorem section_2_cauchy_riemann_monogenic {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (x : EuclideanPoint (m + 1)) :
    metricCauchyRiemann Gt f x = 0 ↔ metricDirac Gt f x = 0 := sorry

/-! ## §3: The anisotropic Plemelj–Sokhotski formulae ([BDKD07b, §3], pp. 449–450) -/

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (m + 1)

/-! The transforms and their limits. -/

/-- **[BDKD07b, §3], p. 449**: `C_g = ½(ē₀e⁰P_g + ē⁰Q_g)`. -/
theorem section_3_split {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (x : EuclideanPoint (m + 1)) :
    metricCauchyKernel Gt x = (1 / 2 : ℝ) •
      (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 *
          algebraMap ℝ _ (metricPoissonKernel Gt x) +
        cliffordConj (metricDualBasis Gt 0) * metricConjPoissonKernel Gt x) := sorry

/-- **[BDKD07b, §3], p. 449**: `P_g` is `g`-harmonic. -/
theorem section_3_poisson_harmonic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricLaplacian Gt (fun y => algebraMap ℝ (EuclideanCliffordAlgebra (m + 1))
      (metricPoissonKernel Gt y)) x = 0 := sorry

/-- **[BDKD07b, §3], p. 449**: `Q_g` is `g`-harmonic. -/
theorem section_3_conj_poisson_harmonic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricLaplacian Gt (metricConjPoissonKernel Gt) x = 0 := sorry

/-- **[BDKD07b, §3], p. 449**: `𝒞_g[f] = C_g ∗ f` is `g`-monogenic in `ℝ^{m+1}_±`. -/
theorem section_3_cauchy_monogenic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : Continuous fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricMonogenicOn Gt (metricCauchyIntegral Gt f) (offHyperplane m) := sorry

/-- **[BDKD07b, §3], p. 449**: `𝒫_g[f] = P_g ∗ f` is `g`-harmonic in `ℝ^{m+1}_±`. -/
theorem section_3_poisson_transform_harmonic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricHarmonicOn Gt (metricPoissonTransform Gt f) (offHyperplane m) := sorry

/-- **[BDKD07b, §3], p. 449**: `𝒬_g[f] = Q_g ∗ f` is `g`-harmonic in `ℝ^{m+1}_±`. -/
theorem section_3_conj_poisson_transform_harmonic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricHarmonicOn Gt (metricConjPoissonTransform Gt f) (offHyperplane m) := sorry

/-- **[BDKD07b, §3], p. 449**: `𝒞_g[f] = (ē₀e⁰/2) 𝒫_g[f] + (ē⁰/2) 𝒬_g[f]` in `ℝ^{m+1}_±`. -/
theorem section_3_transform_split {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : Continuous fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) {x : EuclideanPoint (m + 1)}
    (hx : x ∈ offHyperplane m) :
    metricCauchyIntegral Gt f x =
      (1 / 2 : ℝ) • (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 *
          metricPoissonTransform Gt f x +
        cliffordConj (metricDualBasis Gt 0) * metricConjPoissonTransform Gt f x) := sorry

/-- **[BDKD07b, §3], p. 449**: `lim_{x⁰→0+} P_g(x⁰, x̲) = δ(x̲)/√det G̃`. -/
theorem section_3_poisson_limit {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricPoissonKernel Gt (Fin.cons t y) * φ y) (𝓝[>] 0)
      (𝓝 (φ 0 / √Gt.det)) := sorry

/-- **[BDKD07b, §3], p. 449**: the principal value `H_g = √det G̃ (2/a_{m+1}) Pv x̲̄/|x̲|^{m+1}`
exists, in the frame `e_{k+1}`. -/
theorem section_3_hilbert_kernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ z in metricOuter Gt ε, φ z • 𝔈 (metricHilbertKernel Gt z)) (𝓝[>] 0)
        (𝓝 (𝔈 (metricHilbertPairing Gt φ))) ∧
      𝔈 (metricHilbertPairing Gt φ) = ∑ k : Fin m, (√Gt.det * -(2 / sphereArea (m + 1)) *
        metricConjPoissonLimit (spatialBlock Gt) k φ) • 𝔈 (metricBasis Gt k.succ) := sorry

/-- **[BDKD07b, §3], p. 449**, corrected: `lim_{x⁰→0+} Q_g(x⁰, x̲) = (H_g + w δ)/√det G̃`
(the printed `H_g/√det G̃` is `section_3_conj_poisson_limit_printed`). -/
theorem section_3_conj_poisson_limit {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, φ y • 𝔈 (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[>] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertPairing Gt φ + φ 0 • metricShiftVector Gt)))) := sorry

/-- **[BDKD07b, §3], p. 449**: `lim_{x⁰→0+} 𝒫_g[f] = f/√det G̃`. -/
theorem section_3_poisson_transform_limit {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricPoissonTransform Gt f (Fin.cons t x))) (𝓝[>] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • f x))) := sorry

/-- **[BDKD07b, §3], p. 449**, corrected: `lim_{x⁰→0±} 𝒬_g[f] = (H_g ∗ f ± w f)/√det G̃` (the
printed `H_g ∗ f/√det G̃` is `section_3_conj_poisson_transform_limit_printed`). -/
theorem section_3_conj_poisson_transform_limit {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricConjPoissonTransform Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertConv Gt f x + metricShiftVector Gt * f x)))) ∧
      Tendsto (fun t => 𝔈 (metricConjPoissonTransform Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertConv Gt f x - metricShiftVector Gt * f x)))) := sorry

/-- **[BDKD07b, §3], p. 449**: the identity behind the corrected limits,
`ē₀e⁰ + ē⁰w = 1`. -/
theorem section_3_identity {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 +
      cliffordConj (metricDualBasis Gt 0) * metricShiftVector Gt = 1 := sorry

/-- **[BDKD07b, §3], p. 450**: `lim_{x⁰→0−} P_g(x⁰, x̲) = −δ(x̲)/√det G̃`. -/
theorem section_3_poisson_limit_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricPoissonKernel Gt (Fin.cons t y) * φ y) (𝓝[<] 0)
      (𝓝 (-(φ 0 / √Gt.det))) := sorry

/-- **[BDKD07b, §3], p. 450**: `lim_{x⁰→0−} Q_g(x⁰, x̲) = (H_g − w δ)/√det G̃`. -/
theorem section_3_conj_poisson_limit_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, φ y • 𝔈 (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[<] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertPairing Gt φ - φ 0 • metricShiftVector Gt)))) := sorry

/-- **[BDKD07b, §3], p. 450**: `lim_{x⁰→0−} 𝒫_g[f] = −f/√det G̃`. -/
theorem section_3_poisson_transform_limit_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricPoissonTransform Gt f (Fin.cons t x))) (𝓝[<] 0)
      (𝓝 (𝔈 (-((√Gt.det)⁻¹ • f x)))) := sorry

/-! ## §4: The anisotropic Hilbert transform ([BDKD07b, §4], pp. 450–451) -/

/-- **[BDKD07b, §§3–4, (3)], pp. 449–450**, corrected: the anisotropic Plemelj–Sokhotski formulae
`lim_{x⁰→0±} 𝒞_g[f] = (1/√det G̃)(±½ f + ½ 𝓗_g[f])` (the printed `±½ ē₀e⁰ f` is
`equation_3_printed`). -/
theorem equation_3 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) ∧
      Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ •
          (-((1 / 2 : ℝ) • f x) + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) := sorry

/-- **[BDKD07b, §4], p. 450**: for `g₀₁ = ⋯ = g₀ₘ = 0` (the case of [Felsberg]), `ē₀e⁰ = 1`. -/
theorem section_4_felsberg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (hu : mixedRow Gt = 0) : cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 = 1 := sorry

/-- **[BDKD07b, §4], p. 450**: `ℱ_g[f](x̲) = ℱ[f](Gx̲)`, `G` being symmetric. -/
theorem section_4_fourier {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian)
    (f : EuclideanPoint m → ℂ) (x : EuclideanPoint m) :
    metricFourier G f x = euclidFourier f (G *ᵥ x) := sorry

/-- **[BDKD07b, §4, (P1)], p. 450**: `𝓗_g` is translation invariant. -/
theorem property_1 (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) (s x : EuclideanPoint m) :
    metricHilbertTransform Gt (fun y => f (y - s)) x = metricHilbertTransform Gt f (x - s) := sorry

/-- **[BDKD07b, §4, (P2)], p. 451**: `𝓗_g` is dilation invariant. -/
theorem property_2 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) {a : ℝ} (ha : 0 < a) (x : EuclideanPoint m) :
    metricHilbertTransform Gt (fun y => f (a • y)) x = metricHilbertTransform Gt f (a • x) := sorry

/-- **[BDKD07b, §4, (P2)], p. 451**: the kernel `H_g` is a homogeneous distribution of degree
`−m`. -/
theorem property_2_homogeneous {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {a : ℝ}
    (ha : 0 < a) : metricHilbertPairing Gt (fun z => φ (a⁻¹ • z)) = metricHilbertPairing Gt φ := sorry

/-- **[BDKD07b, §4, (P3)], p. 451**: `𝓗_g` is a bounded operator on `L₂(ℝᵐ)`. -/
theorem property_3 (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (F : CliffordFrameL2 m) :
    ‖metricHilbertL2 Gt F‖ ≤ ‖metricHilbertL2 Gt‖ * ‖F‖ := sorry

/-- **[BDKD07b, §4, (P3)], p. 451**: on test functions, `𝓗_g` on `L₂(ℝᵐ)` is the principal value
transform `𝓗_g[f] = ē⁰ H_g ∗ f`. -/
theorem property_3_principal_value (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ ∞ fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (A : Finset (Fin (m + 1))) :
    ((metricHilbertL2 Gt (cliffordTestL2 hf hfc)).ofLp A : EuclideanSpace ℝ (Fin m) → ℂ)
      =ᵐ[volume] fun y =>
        ((𝔈 (metricHilbertTransform Gt f (euclideanSpaceEquiv m y)) A : ℝ) : ℂ) := sorry

/-- **[BDKD07b, §4, (4)], p. 451**: the Fourier symbol
`ℱ_g[H_g](x̲) = √(det G̃/det G) i x̲/|x̲|`. -/
theorem equation_4 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (x : EuclideanPoint m) :
    metricHilbertSymbol Gt (WithLp.toLp 2 (spatialBlock Gt *ᵥ x)) =
      (√(Gt.det / (spatialBlock Gt).det) / √(metricSq (spatialBlock Gt) x)) •
        (Complex.I ⊗ₜ[ℝ] metricVector Gt (Fin.cons 0 x)) := sorry

/-- **[BDKD07b, §4, (P4)], p. 451**: `(𝓗_g)² = g⁰⁰ (det G̃/det G) 𝟏`. -/
theorem property_4 (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (F : CliffordFrameL2 m) :
    metricHilbertL2 Gt (metricHilbertL2 Gt F) =
      ((Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) : ℝ) : ℂ) • F := sorry

/-- **[BDKD07b, §4, (P4)], p. 451**: the metric related constant is
`g⁰⁰ det G̃/det G = 1`. -/
theorem property_4_constant {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) = 1 := sorry

/-- **[BDKD07b, §4, (P5)], p. 451**: `𝓗_g` is selfadjoint. -/
theorem property_5 (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (F F' : CliffordFrameL2 m) : ⟪metricHilbertL2 Gt F, F'⟫ = ⟪F, metricHilbertL2 Gt F'⟫ := sorry

/-- **[BDKD07b, §4, (P6)], p. 451**: `𝓗_g` arises from the non-tangential boundary values of
`𝒞_g`, as in (3) (corrected). -/
theorem property_6 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) ∧
      Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ •
          (-((1 / 2 : ℝ) • f x) + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) := sorry

/-- **[BDKD07b, §4], p. 451**: the factorization `G = BᵀB`. -/
theorem section_4_factorization {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (metricFactor G)ᵀ * metricFactor G = G := sorry

/-- **[BDKD07b, §4], p. 451**: `𝓗̃_g = √(det G/(g⁰⁰ det G̃)) 𝓗_g` is unitary. -/
theorem section_4_unitary (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    (∀ F F' : CliffordFrameL2 m,
      ⟪((√((spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det)) : ℝ) : ℂ) • metricHilbertL2 Gt F,
        ((√((spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det)) : ℝ) : ℂ) • metricHilbertL2 Gt F'⟫ =
        ⟪F, F'⟫) ∧
      ∀ F : CliffordFrameL2 m,
        ((√((spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det)) : ℝ) : ℂ) • metricHilbertL2 Gt
          (((√((spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det)) : ℝ) : ℂ) • metricHilbertL2 Gt F) =
            F := sorry

/-! ## §5: Concluding remark ([BDKD07b, §5], pp. 451–452) -/

/-- **[BDKD07b, §5], p. 452**: `det G̃ = det G (g₀₀ − uᵀG⁻¹u)`. -/
theorem section_5_det {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    Gt.det = (spatialBlock Gt).det * schurComplement Gt := sorry

/-- **[BDKD07b, §5], p. 452**: given `G` and `det G̃`, the equation
`g₀₀ − uᵀG⁻¹u = det G̃/det G` has the two solutions `(det G̃/det G, 0)` and
`(det G̃/det G + (G⁻¹)₁₁, (1, 0, …, 0))`. -/
theorem section_5_two_solutions (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (d : ℝ) :
    schurComplement (blockMetric (d / G.det) 0 G) = d / G.det ∧
      schurComplement (blockMetric (d / G.det + G⁻¹ 0 0) (Pi.single 0 1) G) = d / G.det ∧
      blockMetric (d / G.det) 0 G ≠ blockMetric (d / G.det + G⁻¹ 0 0) (Pi.single 0 1) G := sorry

/-- **[BDKD07b, §5], p. 452**: the Hilbert transform does not determine the mother metric: every
`(g₀₀, u)` with `g₀₀ − uᵀG⁻¹u = c²/det G` gives a metric `G̃` on `ℝ^{m+1}` with the Hilbert kernel
`c (2/a_{m+1}) x̲̄/|x̲|_G^{m+1}`. -/
theorem section_5_mother_metric {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {c : ℝ}
    (hc : 0 < c) {g₀₀ : ℝ} {u : Fin m → ℝ} (h : g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) = c ^ 2 / G.det) :
    (blockMetric g₀₀ u G).PosDef ∧ √(blockMetric g₀₀ u G).det = c ∧
      spatialBlock (blockMetric g₀₀ u G) = G ∧ ∀ z : EuclideanPoint m,
        metricHilbertKernel (blockMetric g₀₀ u G) z = c • ((2 / sphereArea (m + 1) *
          metricSq G z ^ (-((m : ℝ) + 1) / 2)) •
            cliffordConj (metricVector (blockMetric g₀₀ u G) (Fin.cons 0 z))) := sorry

/-! ## Errata: the printed forms that fail -/

/-- **[BDKD07b, §2], p. 448**, as printed: "`∂_g E_g = δ`" fails for `G̃ = 4·𝟏`; it is
`δ/√det G̃` (`section_2_fundamental_solution`). -/
theorem section_2_fundamental_solution_printed {n : ℕ} (hn : 0 < n) :
    ∃ Gt : Matrix (Fin n) (Fin n) ℝ, Gt.PosDef ∧
      metricDistributionalDirac Gt (cliffordOfFun (metricFundamentalSolution Gt)) ≠
        cliffordDelta n := sorry

/-- **[BDKD07b, §2], p. 448**, as printed: "`Δ_g F_g = δ`" fails for `G̃ = 4·𝟏`, `n ≥ 3`; it is
`δ/√det G̃` (`section_2_laplace_fundamental`). -/
theorem section_2_laplace_fundamental_printed {n : ℕ} (hn : 3 ≤ n) :
    ∃ Gt : Matrix (Fin n) (Fin n) ℝ, Gt.PosDef ∧ ∃ φ : EuclideanPoint n → ℝ, ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧ ∫ x, metricNewtonKernel Gt x * metricLaplacianReal Gt φ x ≠ φ 0 := sorry

/-- **[BDKD07b, §2], p. 448**, as printed: "`D_g C_g = ē₀e⁰δ`" fails for `G̃ = 4·𝟏`; it is
`ē₀e⁰δ/√det G̃` (`section_2_cauchy_riemann_kernel`). -/
theorem section_2_cauchy_riemann_kernel_printed :
    ∃ Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Gt.PosDef ∧ ∃ φ : 𝓓(euclideanOpens (m + 1), ℝ),
      metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ ≠
        φ 0 • 𝔈 (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0) := sorry

/-- **[BDKD07b, §3], p. 449**, as printed: "`lim_{x⁰→0+} Q_g = H_g/√det G̃`" fails, `m ≥ 1`: the
term `w δ/√det G̃` is missing (`section_3_conj_poisson_limit`). -/
theorem section_3_conj_poisson_limit_printed :
    ¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ φ : EuclideanPoint (m + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun t => ∫ y, φ y • euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1)
            ((√Gt.det)⁻¹ • metricHilbertPairing Gt φ))) := sorry

/-- **[BDKD07b, §3], p. 449**, as printed: "`lim_{x⁰→0+} 𝒬_g[f] = H_g ∗ f/√det G̃`" fails,
`m ≥ 1`: the term `w f/√det G̃` is missing (`section_3_conj_poisson_transform_limit`). -/
theorem section_3_conj_poisson_transform_limit_printed :
    ¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
      ContDiff ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      HasCompactSupport (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      ∀ x, Tendsto (fun t => euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricConjPoissonTransform Gt f (Fin.cons t x))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1)
            ((√Gt.det)⁻¹ • metricHilbertConv Gt f x))) := sorry

/-- **[BDKD07b, §§3–4, (3)], pp. 449–450**, as printed: "`lim_{x⁰→0±} 𝒞_g[f] =
(1/√det G̃)(±½ ē₀e⁰ f + ½ 𝓗_g[f])`" fails, `m ≥ 1`, for both signs: it is `±½ f`
(`equation_3`). -/
theorem equation_3_printed :
    (¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
      ContDiff ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      HasCompactSupport (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      ∀ x, Tendsto (fun t => euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1) ((√Gt.det)⁻¹ •
            ((1 / 2 : ℝ) • (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * f x) +
              (1 / 2 : ℝ) • metricHilbertTransform Gt f x))))) ∧
    (¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
      ContDiff ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      HasCompactSupport (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      ∀ x, Tendsto (fun t => euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[<] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1) ((√Gt.det)⁻¹ •
            (-((1 / 2 : ℝ) • (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * f x)) +
              (1 / 2 : ℝ) • metricHilbertTransform Gt f x))))) := sorry

/-! ## The conference version ([BDKD07b, conference version], IKM 2006, pp. 1–15)

The statements and claim-making displays of the conference version that the journal version does
not print; the others are the journal version's statements above (see the module docstring). -/

/-- **[BDKD07b, conference version, Lemma 2.1], p. 3**: `(gᵏˡ)_{k,l=1,…,m} = G⁻¹` if and only if
(C1) `g₀₀g⁰⁰ = 1` and (C2) `g₀₁ = ⋯ = g₀ₘ = 0`. -/
theorem conference_lemma_2_1 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    (Gt⁻¹).submatrix Fin.succ Fin.succ = (spatialBlock Gt)⁻¹ ↔
      Gt 0 0 * Gt⁻¹ 0 0 = 1 ∧ mixedRow Gt = 0 := sorry

/-- **[BDKD07b, conference version, proof of Lemma 2.1], p. 3**: (C2) implies
`g⁰¹ = ⋯ = g⁰ᵐ = 0`. -/
theorem conference_lemma_2_1_dual {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (hu : mixedRow Gt = 0) (k : Fin m) : Gt⁻¹ 0 k.succ = 0 := sorry

/-- **[BDKD07b, conference version, (2.2)–(2.6)], pp. 3–4**: the entries of `G̃G̃⁻¹ = 𝟏`,
`∑ₛ gₖₛgˢˡ = δₖˡ`. -/
theorem conference_equation_2_2 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (k l : Fin (m + 1)) : ∑ s, Gt k s * Gt⁻¹ s l = if k = l then 1 else 0 := sorry

/-- **[BDKD07b, conference version, (2.7)], p. 4**: if `(gᵏˡ)_{k,l≥1} = G⁻¹`, then
`g_{k0}g^{0l} = 0` for `k, l ≥ 1`. -/
theorem conference_equation_2_7 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (h : (Gt⁻¹).submatrix Fin.succ Fin.succ = (spatialBlock Gt)⁻¹) (k l : Fin m) :
    Gt k.succ 0 * Gt⁻¹ 0 l.succ = 0 := sorry

/-- **[BDKD07b, conference version, Remark 2.2], p. 4**: `(gᵏˡ)_{k,l≥1} = G⁻¹` exactly when the
`e₀`-direction is orthogonal to `e₁, …, eₘ`, and exactly when `e⁰` is orthogonal to
`e¹, …, eᵐ`. -/
theorem conference_remark_2_2 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    ((Gt⁻¹).submatrix Fin.succ Fin.succ = (spatialBlock Gt)⁻¹ ↔ ∀ k : Fin m,
      metricBasis Gt 0 * metricBasis Gt k.succ + metricBasis Gt k.succ * metricBasis Gt 0 = 0) ∧
    ((Gt⁻¹).submatrix Fin.succ Fin.succ = (spatialBlock Gt)⁻¹ ↔ ∀ k : Fin m,
      metricDualBasis Gt 0 * metricDualBasis Gt k.succ +
        metricDualBasis Gt k.succ * metricDualBasis Gt 0 = 0) := sorry

/-- **[BDKD07b, conference version, §2], p. 5**: `xy = −⟨x, y⟩_g + x ∧ y`,
`x ∧ y = ½ xᵏyˡ(eₖeₗ − eₗeₖ)`. -/
theorem conference_section_2_wedge {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x y : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt y = algebraMap ℝ (EuclideanCliffordAlgebra n)
        (-metricInner Gt x y) + (1 / 2 : ℝ) • ∑ k, ∑ l, (x k * y l) •
          (metricBasis Gt k * metricBasis Gt l - metricBasis Gt l * metricBasis Gt k) := sorry

/-- **[BDKD07b, conference version, §2], p. 6**: the norm in `C_g`'s second form,
`|x⁰ + e⁰x̲|² = (x⁰ + e⁰x̲)(x⁰ + e⁰x̲)‾ = (x⁰)² + g⁰⁰|x̲|²_G`. -/
theorem conference_section_2_norm {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (t : ℝ) (y : EuclideanPoint m) :
    (algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) t +
        metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) *
      cliffordConj (algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) t +
        metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) =
      algebraMap ℝ (EuclideanCliffordAlgebra (m + 1))
        (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) := sorry

/-- **[BDKD07b, conference version, §2], p. 6**, for `g₀₁ = ⋯ = g₀ₘ = 0`:
`C_g(x) = (g⁰⁰)^{(m+1)/2}(1/a_{m+1})(x⁰ + e⁰x̲)/|x⁰ + e⁰x̲|^{m+1}` (as printed, for every `G̃`,
`conference_section_2_cauchy_kernel_printed`). -/
theorem conference_section_2_cauchy_kernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (hu : mixedRow Gt = 0) (t : ℝ) (y : EuclideanPoint m) :
    metricCauchyKernel Gt (Fin.cons t y) = ((sphereArea (m + 1))⁻¹ *
      Gt⁻¹ 0 0 ^ (((m : ℝ) + 1) / 2) *
        (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^ (-((m : ℝ) + 1) / 2)) •
      (algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) t +
        metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) := sorry

/-- **[BDKD07b, conference version, §3], p. 6**, for `g₀₁ = ⋯ = g₀ₘ = 0`:
`P_g(x) = (2/a_{m+1})(g⁰⁰)^{(m+1)/2} x⁰/|x⁰ + e⁰x̲|^{m+1}` (as printed, for every `G̃`,
`conference_section_3_poisson_kernel_printed`). -/
theorem conference_section_3_poisson_kernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (hu : mixedRow Gt = 0) (t : ℝ) (y : EuclideanPoint m) :
    metricPoissonKernel Gt (Fin.cons t y) = 2 / sphereArea (m + 1) *
      Gt⁻¹ 0 0 ^ (((m : ℝ) + 1) / 2) *
        (t * (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^ (-((m : ℝ) + 1) / 2)) := sorry

/-- **[BDKD07b, conference version, §3], p. 7**, for `g₀₁ = ⋯ = g₀ₘ = 0`:
`Q_g(x) = (2/a_{m+1})(g⁰⁰)^{(m+1)/2} x̲̄/|x⁰ + e⁰x̲|^{m+1}` (as printed, for every `G̃`,
`conference_section_3_conj_poisson_kernel_printed`). -/
theorem conference_section_3_conj_poisson_kernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (hu : mixedRow Gt = 0) (t : ℝ) (y : EuclideanPoint m) :
    metricConjPoissonKernel Gt (Fin.cons t y) = (2 / sphereArea (m + 1) *
      Gt⁻¹ 0 0 ^ (((m : ℝ) + 1) / 2) *
        (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^ (-((m : ℝ) + 1) / 2)) •
      cliffordConj (metricVector Gt (Fin.cons 0 y)) := sorry

/-- **[BDKD07b, conference version, proof of Lemma 3.1], p. 7**: the factorization
`G̃ = (1, 0ᵀ; 0, Bᵀ)(g₀₀, vᵀ; v, 𝔼ₘ)(1, 0ᵀ; 0, B)`, `G = BᵀB`, `v = (Bᵀ)⁻¹u`. -/
theorem conference_lemma_3_1_factorization {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.det ≠ 0)
    (g₀₀ : ℝ) (u : Fin m → ℝ) :
    blockMetric g₀₀ u (Bᵀ * B) =
      blockMetric 1 0 Bᵀ * blockMetric g₀₀ (Bᵀ⁻¹ *ᵥ u) 1 * blockMetric 1 0 B := sorry

/-- **[BDKD07b, conference version, proof of Lemma 3.1], p. 7**: `det(1, 0ᵀ; 0, B) = det B` and
`vᵀv = uᵀG⁻¹u`. -/
theorem conference_lemma_3_1_det (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    (blockMetric 1 0 B).det = B.det ∧
      (Bᵀ⁻¹ *ᵥ u) ⬝ᵥ (Bᵀ⁻¹ *ᵥ u) = u ⬝ᵥ ((Bᵀ * B)⁻¹ *ᵥ u) := sorry

/-- **[BDKD07b, conference version, Lemma 3.2], p. 8**: for `x̂ = e₀ + x̲`,
`∫_{ℝᵐ} dV(x̲)/|x̂|^{m+1} = a_{m+1}/(2√det G̃)`. -/
theorem conference_lemma_3_2 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    ∫ y : EuclideanPoint m, metricSq Gt (Fin.cons 1 y) ^ (-((m : ℝ) + 1) / 2) =
      sphereArea (m + 1) / (2 * √Gt.det) := sorry

/-- **[BDKD07b, conference version, proof of Lemma 3.2], p. 8**: `|x̂|² = |x̲ + G⁻¹u|²_G +
(g₀₀ − uᵀG⁻¹u)`, the first display read without the eigenbasis `A`. -/
theorem conference_lemma_3_2_square {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (y : EuclideanPoint m) :
    metricSq Gt (Fin.cons 1 y) =
      metricSq (spatialBlock Gt) (y + metricShift Gt) + schurComplement Gt := sorry

/-- **[BDKD07b, conference version, proof of Lemma 3.2], p. 8**: for
`x̲ = √(det G̃/det G) B⁻¹x̲'' − G⁻¹u`, `|x̂|² = (det G̃/det G)(∑ⱼ (x''ʲ)² + 1)`. -/
theorem conference_lemma_3_2_scaled {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (z : Fin m → ℝ) :
    metricSq Gt (Fin.cons 1 (√(Gt.det / (spatialBlock Gt).det) •
        ((metricFactor (spatialBlock Gt))⁻¹ *ᵥ z) - metricShift Gt)) =
      Gt.det / (spatialBlock Gt).det * (z ⬝ᵥ z + 1) := sorry

/-- **[BDKD07b, conference version, proof of Lemma 3.2], p. 9**: the classical result
`∫_{ℝᵐ} dV(x̲'')/[1 + ∑ⱼ (x''ʲ)²]^{(m+1)/2} = a_{m+1}/2`. -/
theorem conference_lemma_3_2_classical :
    ∫ z : Fin m → ℝ, (1 + z ⬝ᵥ z) ^ (-((m : ℝ) + 1) / 2) = sphereArea (m + 1) / 2 := sorry

/-- **[BDKD07b, conference version, (3.2)], p. 9**: for `h` integrable with `∫ h = 1`,
`h̃(x⁰, x̲) = (x⁰)^{−m}h(x̲/x⁰) → δ` as `x⁰ → 0+`, against continuous `φ` of compact support. -/
theorem conference_equation_3_2 {h : (Fin m → ℝ) → ℝ} (hh : Integrable h) (h1 : ∫ v, h v = 1)
    {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => ∫ y, (t ^ m)⁻¹ * h (t⁻¹ • y) * φ y) (𝓝[>] 0) (𝓝 (φ 0)) := sorry

/-- **[BDKD07b, conference version, proof of Proposition 3.3], p. 9**: by Lemma 3.2,
`h(x̲) = (2√det G̃/a_{m+1}) 1/|x̂|^{m+1}` satisfies (3.2). -/
theorem conference_proposition_3_3_mass {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    ∫ y : EuclideanPoint m, 2 * √Gt.det / sphereArea (m + 1) *
      metricSq Gt (Fin.cons 1 y) ^ (-((m : ℝ) + 1) / 2) = 1 := sorry

/-- **[BDKD07b, conference version, §4], p. 13**: `|G⁻¹a| = [(G⁻¹a)ᵀG(G⁻¹a)]^{1/2} =
[aᵀG⁻¹a]^{1/2}`. -/
theorem conference_section_4_norm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (a : Fin m → ℝ) :
    metricSq G (G⁻¹ *ᵥ a) = metricSq G⁻¹ a := sorry

/-- **[BDKD07b, conference version, §4], p. 13**, corrected: for the tempered distribution
`f(x̲) = exp(2πi⟨a, x̲⟩)`, `𝓗_g[f] = i ē⁰ √(det G̃/det G) (G⁻¹a)/|G⁻¹a| f`, as distributions on the
test functions `φ` with Fourier transform of compact support off the origin, through
`𝓗_g = ∑ₖ aₖ ⊗ Rₖ`, `aₖ = −√det G̃ ē⁰ e_{k+1}` (the printed `√(det G̃/(det G)³)` is
`conference_section_4_example_printed`). -/
theorem conference_section_4_example {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (a : EuclideanSpace ℝ (Fin m)) {φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hφ0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) :
    -∑ k : Fin m, (∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) *
        (metricRieszL2 (spatialBlock Gt) k (φ.toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ) x) ⊗ₜ[ℝ]
          metricHilbertCoeff Gt k =
      (Complex.I * ∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) * φ x) ⊗ₜ[ℝ]
        ((√(Gt.det / (spatialBlock Gt).det) /
            √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp))) •
          (cliffordConj (metricDualBasis Gt 0) *
            metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp)))) := sorry

/-! ### Errata of the conference version -/

/-- **[BDKD07b, conference version, §2], p. 6**, as printed: "`D_g = ē₀∂_g = ∂ₓ₀ + ē₀∂̲_g`"
fails for `G̃ = (2, e₁ᵀ; e₁, 𝟏)` and `f = x⁰`; it is `ē₀e⁰∂ₓ₀ + ē₀∂̲_g`
(`section_2_cauchy_riemann`). -/
theorem conference_section_2_cauchy_riemann_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1 + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
        ContDiff ℝ ∞ (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        ∀ x, metricCauchyRiemann Gt f x =
          smoothPartial 0 f x + cliffordConj (metricBasis Gt 0) * metricSpatialDirac Gt f x := sorry

/-- **[BDKD07b, conference version, §2], p. 6**, as printed: "`∂_g = e⁰D_g`" fails for the same
`G̃` and `f = x⁰`: `e⁰ē₀ ≠ 1` unless `g₀₁ = ⋯ = g₀ₘ = 0` (`D_g f = 0 ⟺ ∂_g f = 0` holds,
`section_2_cauchy_riemann_monogenic`). -/
theorem conference_section_2_dirac_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1 + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
        ContDiff ℝ ∞ (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        ∀ x, metricDirac Gt f x = metricDualBasis Gt 0 * metricCauchyRiemann Gt f x := sorry

/-- **[BDKD07b, conference version, §2], p. 6**, as printed: "`C_g(x) = (g⁰⁰)^{(m+1)/2}
(1/a_{m+1})(x⁰ + e⁰x̲)/|x⁰ + e⁰x̲|^{m+1}`" fails for `G̃ = (2, e₁ᵀ; e₁, 𝟏)` at `x = (1, 0)`; it
holds for `g₀₁ = ⋯ = g₀ₘ = 0` (`conference_section_2_cauchy_kernel`). -/
theorem conference_section_2_cauchy_kernel_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (t : ℝ) (y : EuclideanPoint (m + 1)), t ≠ 0 →
        metricCauchyKernel Gt (Fin.cons t y) = ((sphereArea (m + 1 + 1))⁻¹ *
          Gt⁻¹ 0 0 ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
            (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^
              (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) •
          (algebraMap ℝ (EuclideanCliffordAlgebra (m + 1 + 1)) t +
            metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) := sorry

/-- **[BDKD07b, conference version, §3], p. 6**, as printed: "`C_g = ½(P_g + ē⁰Q_g)`" fails for
`G̃ = (2, e₁ᵀ; e₁, 𝟏)` at `x = (1, 0)`; it is `½(ē₀e⁰P_g + ē⁰Q_g)` (`section_3_split`). -/
theorem conference_section_3_split_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ x : EuclideanPoint (m + 1 + 1), x 0 ≠ 0 →
        metricCauchyKernel Gt x = (1 / 2 : ℝ) •
          (algebraMap ℝ (EuclideanCliffordAlgebra (m + 1 + 1)) (metricPoissonKernel Gt x) +
            cliffordConj (metricDualBasis Gt 0) * metricConjPoissonKernel Gt x) := sorry

/-- **[BDKD07b, conference version, §3], p. 6**, as printed: "`P_g(x) = (2/a_{m+1})
(g⁰⁰)^{(m+1)/2} x⁰/|x⁰ + e⁰x̲|^{m+1}`" fails for `G̃ = (2, e₁ᵀ; e₁, 𝟏)` at `x = (1, 0)`; it holds
for `g₀₁ = ⋯ = g₀ₘ = 0` (`conference_section_3_poisson_kernel`). -/
theorem conference_section_3_poisson_kernel_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (t : ℝ) (y : EuclideanPoint (m + 1)), t ≠ 0 →
        metricPoissonKernel Gt (Fin.cons t y) = 2 / sphereArea (m + 1 + 1) *
          Gt⁻¹ 0 0 ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
            (t * (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^
              (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) := sorry

/-- **[BDKD07b, conference version, §3], p. 7**, as printed: "`Q_g(x) = (2/a_{m+1})
(g⁰⁰)^{(m+1)/2} x̲̄/|x⁰ + e⁰x̲|^{m+1}`" fails for `G̃ = (2, e₁ᵀ; e₁, 𝟏)` at `x = (1, −e₁)`; it holds
for `g₀₁ = ⋯ = g₀ₘ = 0` (`conference_section_3_conj_poisson_kernel`). -/
theorem conference_section_3_conj_poisson_kernel_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (t : ℝ) (y : EuclideanPoint (m + 1)), t ≠ 0 →
        metricConjPoissonKernel Gt (Fin.cons t y) = (2 / sphereArea (m + 1 + 1) *
          Gt⁻¹ 0 0 ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
            (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^
              (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) •
          cliffordConj (metricVector Gt (Fin.cons 0 y)) := sorry

/-- **[BDKD07b, conference version, §3], p. 7**, as printed: "`𝒞_g[f] = ½𝒫_g[f] +
(ē⁰/2)𝒬_g[f]`" fails for `G̃ = (2, e₁ᵀ; e₁, 𝟏)` and `f` a bump; it is
`(ē₀e⁰/2)𝒫_g[f] + (ē⁰/2)𝒬_g[f]` (`section_3_transform_split`). -/
theorem conference_section_3_transform_split_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
        Continuous (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        HasCompactSupport (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        ∀ x ∈ offHyperplane (m + 1), metricCauchyIntegral Gt f x =
          (1 / 2 : ℝ) • (metricPoissonTransform Gt f x +
            cliffordConj (metricDualBasis Gt 0) * metricConjPoissonTransform Gt f x) := sorry

/-- **[BDKD07b, conference version, §4], p. 13**, as printed: "`𝓗_g[f] = i ē⁰
√(det G̃/(det G)³) (G⁻¹a)/|G⁻¹a| f`" fails for `G̃ = 4·𝟏`, `m ≥ 1`; the factor is
`√(det G̃/det G)` (`conference_section_4_example`). -/
theorem conference_section_4_example_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (a : EuclideanSpace ℝ (Fin (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) →
        (0 : EuclideanSpace ℝ (Fin (m + 1))) ∉
          tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) →
        -∑ k : Fin (m + 1), (∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) *
            (metricRieszL2 (spatialBlock Gt) k (φ.toLp 2) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) ⊗ₜ[ℝ] metricHilbertCoeff Gt k =
          (Complex.I * ∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) * φ x) ⊗ₜ[ℝ]
            ((√(Gt.det / (spatialBlock Gt).det ^ 3) /
                √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp))) •
              (cliffordConj (metricDualBasis Gt 0) *
                metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp)))) := sorry

/-- **[BDKD07b, conference version, §5], p. 15**, as printed: "`g₀₀ − uᵀG⁻¹u = c/det G`" for the
Hilbert kernel `c (2/a_{m+1}) Pv x̲̄/|x̲|^{m+1}` fails for `G = 𝟏`, `c = 4`; it is `c²/det G`
(`section_5_mother_metric`). -/
theorem conference_section_5_printed :
    ¬ ∀ G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, G.PosDef → ∀ c : ℝ, 0 < c →
      ∀ (g₀₀ : ℝ) (u : Fin (m + 1) → ℝ), g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) = c / G.det →
        ∀ z : EuclideanPoint (m + 1),
          metricHilbertKernel (blockMetric g₀₀ u G) z = c • ((2 / sphereArea (m + 1 + 1) *
            metricSq G z ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) •
              cliffordConj (metricVector (blockMetric g₀₀ u G) (Fin.cons 0 z))) := sorry

end CliffordAnalysis.Comparator.BDKD07b
