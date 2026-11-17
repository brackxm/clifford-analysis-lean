/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MetricHilbertL2

/-!
# [BDKD07b]: A metric dependent Hilbert transform in Clifford analysis

F. Brackx, B. De Knock and H. De Schepper, "A metric dependent Hilbert transform in Clifford
analysis," *Bull. Belg. Math. Soc. Simon Stevin* 14 (2007), no. 3, 445–453,
doi:10.36045/bbms/1190994205, Zbl 1158.30035. Read in the published version (11 pp., a cover and
the printed pages 445–453), whose printed pages are cited. §1, pp. 445–446: introduction. §2,
pp. 447–448: the metric dependent Clifford toolbox, (1)–(2) (p. 447), `∂_g`, `E_g`, `Δ_g`, `F_g`,
`D_g`, `C_g` (p. 448). §3, pp. 449–450: the split of `C_g`, the transforms `𝒞_g`, `𝒫_g`, `𝒬_g`
and their limits on `x⁰ = 0`. §4, pp. 450–451: `𝓗_g`, (3) (p. 450), the anisotropic Fourier
transform (p. 450), (P1) (p. 450), (P2)–(P6) with (4) and the unitary `𝓗̃_g` (p. 451). §5,
pp. 451–452: concluding remark, the mother metric (p. 452).

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library. The setting: the metric tensor `G̃ = (g_{kl})` on `ℝⁿ`, `n = m + 1`
(`Gt`, positive definite `Gt.PosDef`), `G` its block on `ℝᵐ` (`spatialBlock Gt`), `G̃⁻¹ = (gᵏˡ)`
(`Gt⁻¹`), the row `u = (g₀₁, …, g₀ₘ)` (`mixedRow Gt`), `|x|²_g = xᵀG̃x` (`metricSq`); the Clifford
algebra `ℝ_{0,m+1}` over `(ℝ^{m+1}, G̃)` modelled in `Cl_{0,n}` (`EuclideanCliffordAlgebra n`,
through `metricCliffordEquiv`), the covariant and contravariant bases `e_k`, `eᵏ`
(`metricBasis Gt k`, `metricDualBasis Gt k`), the vector `x = ∑ eₖxᵏ` (`metricVector Gt x`), `e_A`
(`metricMonomial Gt A`), `[a]_k` (`metricGradePart`), `⟨x, y⟩_g` (`metricInner Gt x y`), the
conjugation (`cliffordConj`); `∂_g`, `Δ_g` (`metricDirac`, `metricLaplacian`, scalar
`metricLaplacianReal`), `g`-monogenic and `g`-harmonic (`MetricMonogenicOn`, `MetricHarmonicOn`),
`E_g` (`metricFundamentalSolution`), `F_g` (`metricNewtonKernel`), `D_g` (`metricCauchyRiemann`,
its distributional form `metricDistributionalCauchyRiemann`), `∂̲_g` (`metricSpatialDirac`), `C_g`
(`metricCauchyKernel`), `a_n` (`sphereArea n`), `δ` (`cliffordDelta`); `P_g`, `Q_g`
(`metricPoissonKernel`, `metricConjPoissonKernel`), `x = (x⁰, x̲)` (`Fin.cons x⁰ x̲`),
`x⁰ ≠ 0` (`offHyperplane m`), `𝒞_g[f]`, `𝒫_g[f]`, `𝒬_g[f]` (`metricCauchyIntegral`,
`metricPoissonTransform`, `metricConjPoissonTransform`), `H_g` (`metricHilbertKernel`, as a
principal value distribution `metricHilbertPairing`), `H_g ∗ f` (`metricHilbertConv`), `𝓗_g[f]`
(`metricHilbertTransform`); `ℱ`, `ℱ_g` (`euclidFourier`, `metricFourier`), the Fourier symbol of
`H_g` (`metricHilbertSymbol`); `L₂(ℝᵐ)` with values in `ℝ_{0,m+1}` (`CliffordFrameL2 m`),
`𝓗_g` on it (`metricHilbertL2`), the embedding of test functions (`cliffordTestL2`); `B` with
`G = BᵀB` (`metricFactor`); the mother metric from `(g₀₀, u, G)` (`blockMetric`), `g₀₀ − uᵀG⁻¹u`
(`schurComplement`).

Where the formal statement departs from the paper:

* the Clifford algebra over `(ℝⁿ, G̃)` is modelled in `Cl_{0,n}`, `e_k = ι(L std_k)` with
  `LᵀL = G̃` (`metricFactor`), isomorphic to the universal algebra of `−xᵀG̃x`
  (`metricCliffordEquiv`); the components `a_A` of `a` are those in the basis `e_A`
  (`metricCliffordBasis`), Clifford-valued functions are measured, differentiated and integrated
  in the orthonormal frame `ε_A` of `Cl_{0,n}` (`euclideanCliffordCoordinateEquiv`), and "its
  components are `g`-harmonic" is read for the frame components `f_A e_∅`;
* "`g`-monogenic ⇒ `g`-harmonic" is proved for `f` of class `C²` (the paper asks `C¹`);
* the fundamental solutions are distributional: `∂_g E_g` as a Clifford distribution, `Δ_g F_g`
  through `∫ F_g Δ_g φ` for real test functions `φ`, `n ≥ 3` (for `n = 2`, `F_g` has the factor
  `1/(m − 1) = 1/0`), `D_g C_g` through its pairing with a real test function;
* the transforms `𝒞_g[f]`, `𝒫_g[f]`, `𝒬_g[f]` are taken for `f` continuous (for the limits `C¹`)
  with compact support, not for `f ∈ L₂(ℝᵐ)` or tempered; their `g`-monogenicity and
  `g`-harmonicity are on `x⁰ ≠ 0`, the union of both half spaces;
* the distributional limits of `P_g(x⁰, ·)`, `Q_g(x⁰, ·)` are the limits of the pairings with
  real test functions (`C¹` for `Q_g`), those of the transforms pointwise in each Clifford
  coordinate; `Pv` is the limit over the `G`-ellipsoids `|x̲|_G > ε`;
* the paper's limits of `Q_g`, `𝒬_g[f]` and `𝒞_g[f]` are corrected (see *Errata*): the term
  `w δ`, `w = ∑ₖ (G⁻¹u)ₖ eₖ` (`metricShiftVector`), is missing, and with it
  `ē₀e⁰ + ē⁰w = 1` (`metricCauchyRiemann_identity`) turns `±½ ē₀e⁰ f` into `±½ f`; (3) and (P6)
  are stated in the corrected form;
* (P1)–(P2) are stated for the principal value `𝓗_g[f]`, (P2) for `f` `C¹` with compact support;
  "`H_g` is homogeneous of degree `−m`" is `⟨H_g, φ(a⁻¹ ·)⟩ = ⟨H_g, φ⟩`, the degree `−m`
  homogeneity `⟨H_g, φ(·/a)⟩ = aᵐ⟨H_g(a ·), φ⟩` with `H_g(a x̲) = a^{−m} H_g(x̲)`;
* (P3)–(P5) are stated on `CliffordFrameL2 m`, the `ℓ²`-sum over the frame `ε_A` of `L²(ℝᵐ; ℂ)`
  (`ℝᵐ = EuclideanSpace ℝ (Fin m)`), the inner product the scalar part of `∫ f̄ g`; there
  `𝓗_g = ∑ₖ (−√det G̃ ē⁰ e_{k+1}) ⊗ Rₖ`, `Rₖ` the Fourier multipliers with the metric Riesz
  symbols, and `metricHilbertL2_cliffordTestL2` identifies it on test functions with the principal
  value `𝓗_g[f]`; (P3)–(P5) and the unitarity of `𝓗̃_g` need `m ≥ 1`;
* the Fourier transform is that of Lebesgue measure; (4) is the symbol `F[H_g]` at `Gx̲` in
  `ℂ ⊗ ℝ_{0,m+1}`, the paper's `F_g[H_g](x̲) = F[H_g](Gx̲)`;
* in §5 the second solution `(det G̃/det G + (G⁻¹)₁₁, (1, 0, …, 0))` is indexed from `0`; "the
  Hilbert transform does not determine `G̃`" is stated as: every `(g₀₀, u)` with
  `g₀₀ − uᵀG⁻¹u = c²/det G` gives a positive definite `G̃` with the same Hilbert kernel;
* not stated: §1, the signal-processing remarks, the name `g`-conjugate harmonic, the equivalence
  of (P3) with the boundedness of the symbol and of (P2) with the homogeneity of the kernel (each
  side is stated), and "many others may be found straightaway".

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDKD07b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Matrix

open scoped ContDiff Distributions ComplexInnerProductSpace TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis.BDKD07b

/-! ## §2: The Clifford toolbox in a metric dependent setting ([BDKD07b, §2], pp. 447–448) -/

/-- **[BDKD07b, §2], p. 447**: `G` is a metric tensor as well, the restriction of `G̃` to `ℝᵐ`. -/
theorem section_2_spatial_metric {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) : (spatialBlock Gt).PosDef :=
  posDef_spatialBlock hG

/-- **[BDKD07b, §2], p. 447**: the universal Clifford algebra over `(ℝⁿ, G̃)`, its vectors
`x = ∑ eₖxᵏ`. -/
theorem section_2_universal {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x : Fin n → ℝ) :
    metricCliffordEquiv hG (CliffordAlgebra.ι (metricQuadraticForm Gt) x) = metricVector Gt x :=
  metricCliffordEquiv_ι hG x

/-- **[BDKD07b, §2], p. 447**: a vector `x` is the Clifford vector `∑ₖ eₖxᵏ`. -/
theorem section_2_vector {n : ℕ} (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    metricVector Gt x = ∑ k, x k • metricBasis Gt k :=
  metricVector_eq_sum Gt x

/-- **[BDKD07b, §2], p. 447**: `eᵏ = ∑ₗ gᵏˡ eₗ`. -/
theorem section_2_contravariant {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (k : Fin n) : metricDualBasis Gt k = ∑ l, Gt⁻¹ k l • metricBasis Gt l :=
  metricDualBasis_eq_sum hG k

/-- **[BDKD07b, §2], p. 447**: `eₗ = ∑ₖ gₗₖ eᵏ`. -/
theorem section_2_covariant {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (l : Fin n) : metricBasis Gt l = ∑ k, Gt l k • metricDualBasis Gt k :=
  metricBasis_eq_sum hG l

/-- **[BDKD07b, §2], p. 447**: `eⱼeₖ + eₖeⱼ = −2gⱼₖ`. -/
theorem section_2_covariant_relation {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (j k : Fin n) :
    metricBasis Gt j * metricBasis Gt k + metricBasis Gt k * metricBasis Gt j =
      algebraMap ℝ _ (-2 * Gt j k) :=
  metricBasis_mul_add hG j k

/-- **[BDKD07b, §2], p. 447**: `eʲeᵏ + eᵏeʲ = −2gʲᵏ`. -/
theorem section_2_contravariant_relation {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) (j k : Fin n) :
    metricDualBasis Gt j * metricDualBasis Gt k + metricDualBasis Gt k * metricDualBasis Gt j =
      algebraMap ℝ _ (-2 * Gt⁻¹ j k) :=
  metricDualBasis_mul_add hG j k

/-- **[BDKD07b, §2], p. 447**: `eⱼeᵏ + eᵏeⱼ = −2δⱼᵏ`. -/
theorem section_2_mixed_relation {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (j k : Fin n) :
    metricBasis Gt j * metricDualBasis Gt k + metricDualBasis Gt k * metricBasis Gt j =
      algebraMap ℝ _ (-2 * if j = k then 1 else 0) :=
  metricBasis_mul_dualBasis_add hG j k

/-- **[BDKD07b, §2], p. 447**: the products `e_A` form a basis of `ℝ_{0,n}`. -/
theorem section_2_basis {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (A : Finset (Fin n)) : metricCliffordBasis hG A = metricMonomial Gt A :=
  metricCliffordBasis_apply hG A

/-- **[BDKD07b, §2], p. 447**: `a = ∑_A a_A e_A = ∑ₖ [a]ₖ`. -/
theorem section_2_grades {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (a : EuclideanCliffordAlgebra n) :
    ∑ s, (metricCliffordBasis hG).repr a s • metricMonomial Gt s = a ∧
      ∑ k ∈ Finset.range (n + 1), metricGradePart hG k a = a :=
  sum_metricGradePart hG a

/-- **[BDKD07b, §2, (2)], p. 447**: the multiplication rules replace the scalar product by
`⟨x, y⟩_g = ∑ₖ ∑ₗ gₖₗ xᵏ yˡ`: `xy + yx = −2⟨x, y⟩_g`. -/
theorem equation_2 {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (x y : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt y + metricVector Gt y * metricVector Gt x =
      algebraMap ℝ _ (-2 * metricInner Gt x y) :=
  metricVector_mul_add hG x y

/-- **[BDKD07b, §2], p. 447**: for `G̃ = 𝔼`, the traditional Clifford algebra. -/
theorem section_2_euclidean {n : ℕ} :
    metricQuadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) = euclideanQuadraticForm n :=
  metricQuadraticForm_one

/-- **[BDKD07b, §2, (1)–(2)], p. 447**: for `G̃ = 𝔼`, (2) reduces to (1). -/
theorem equation_1 {n : ℕ} (x y : Fin n → ℝ) :
    metricInner (1 : Matrix (Fin n) (Fin n) ℝ) x y = x ⬝ᵥ y :=
  metricInner_one x y

/-- **[BDKD07b, §2], p. 448**: for a vector, `x̄ = −x`. -/
theorem section_2_conj {n : ℕ} (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    cliffordConj (metricVector Gt x) = -metricVector Gt x :=
  cliffordConj_metricVector Gt x

/-- **[BDKD07b, §2], p. 448**: the norm comes from (2): `x² = −|x|²_g`. -/
theorem section_2_norm {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (x : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt x = algebraMap ℝ _ (-metricSq Gt x) :=
  metricVector_mul_self hG x

/-- **[BDKD07b, §2], p. 448**: `Δ_g = −∂_g∂_g = ∑ₖ ∑ₗ gᵏˡ ∂ₓₖ ∂ₓₗ`. -/
theorem section_2_laplace {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f) :
    metricDirac Gt (metricDirac Gt f) = fun x => -metricLaplacian Gt f x :=
  metricDirac_metricDirac hG hf

/-- **[BDKD07b, §2], p. 448**: `E_g(x) = (1/a_n) x̄/|x|ⁿ` is `g`-monogenic off the origin. -/
theorem section_2_fundamental_solution_monogenic {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint n} (hx : x ≠ 0) :
    metricDirac Gt (metricFundamentalSolution Gt) x = 0 :=
  metricDirac_metricFundamentalSolution hG hx

/-- **[BDKD07b, §2], p. 448**, corrected: `E_g` is the fundamental solution of `∂_g` up to the
factor `1/√det G̃`, `∂_g E_g = δ/√det G̃` (the printed `δ` is
`section_2_fundamental_solution_printed`). -/
theorem section_2_fundamental_solution {n : ℕ} (hn : 0 < n) {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) :
    metricDistributionalDirac Gt (cliffordOfFun (metricFundamentalSolution Gt)) =
      (√Gt.det)⁻¹ • cliffordDelta n :=
  metricDistributionalDirac_cliffordOfFun_metricFundamentalSolution hn hG

/-- **[BDKD07b, §2], p. 448**, corrected: `F_g(x) = −1/((n − 2)a_n) |x|^{2−n}` has
`Δ_g F_g = δ/√det G̃`, `n ≥ 3` (the printed `δ` is `section_2_laplace_fundamental_printed`). -/
theorem section_2_laplace_fundamental {n : ℕ} (hn : 3 ≤ n) {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∫ x, metricNewtonKernel Gt x * metricLaplacianReal Gt φ x = φ 0 / √Gt.det :=
  integral_metricNewtonKernel_mul_metricLaplacian hn hG hφ hcs

/-- **[BDKD07b, §2], p. 448**: a `g`-monogenic function is `g`-harmonic, and so are its
components. -/
theorem section_2_harmonic {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hU : IsOpen U) (hf2 : ContDiffOn ℝ 2 (cliffordCoordinates f) U)
    (hf : MetricMonogenicOn Gt f U) :
    MetricHarmonicOn Gt f U ∧
      ∀ A, MetricHarmonicOn Gt (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (euclideanCliffordCoordinateEquiv n (f y) A)) U :=
  metricHarmonicOn_of_metricMonogenicOn hG hU hf2 hf

/-- **[BDKD07b, §2], p. 448**: `D_g = ē₀ ∂_g = ē₀e⁰∂ₓ₀ + ē₀∂̲_g`. -/
theorem section_2_cauchy_riemann {m : ℕ} (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint (m + 1)) :
    metricCauchyRiemann Gt f x =
      cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * smoothPartial 0 f x +
        cliffordConj (metricBasis Gt 0) * metricSpatialDirac Gt f x :=
  metricCauchyRiemann_eq Gt f x

/-- **[BDKD07b, §2], p. 448**: `C_g(x) = (1/a_{m+1}) x̄e⁰/|x|^{m+1}` is `g`-monogenic off the
origin. -/
theorem section_2_cauchy_kernel_monogenic {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricDirac Gt (metricCauchyKernel Gt) x = 0 :=
  metricDirac_metricCauchyKernel hG hx

/-- **[BDKD07b, §2], p. 448**, corrected: `D_g C_g = ē₀e⁰δ/√det G̃` (the printed `ē₀e⁰δ` is
`section_2_cauchy_riemann_kernel_printed`). -/
theorem section_2_cauchy_riemann_kernel {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (φ : 𝓓(euclideanOpens (m + 1), ℝ)) :
    metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ =
      ((√Gt.det)⁻¹ * φ 0) • euclideanCliffordCoordinateEquiv (m + 1)
        (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0) :=
  metricDistributionalCauchyRiemann_cliffordOfFun_metricCauchyKernel hG φ

/-- **[BDKD07b, §2], p. 448**: `g`-monogenicity may equally be expressed by `D_g`. -/
theorem section_2_cauchy_riemann_monogenic {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (x : EuclideanPoint (m + 1)) :
    metricCauchyRiemann Gt f x = 0 ↔ metricDirac Gt f x = 0 :=
  metricCauchyRiemann_eq_zero_iff hG f x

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
        cliffordConj (metricDualBasis Gt 0) * metricConjPoissonKernel Gt x) :=
  metricCauchyKernel_eq_split hG x

/-- **[BDKD07b, §3], p. 449**: `P_g` is `g`-harmonic. -/
theorem section_3_poisson_harmonic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricLaplacian Gt (fun y => algebraMap ℝ (EuclideanCliffordAlgebra (m + 1))
      (metricPoissonKernel Gt y)) x = 0 :=
  metricLaplacian_metricPoissonKernel hG hx

/-- **[BDKD07b, §3], p. 449**: `Q_g` is `g`-harmonic. -/
theorem section_3_conj_poisson_harmonic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricLaplacian Gt (metricConjPoissonKernel Gt) x = 0 :=
  metricLaplacian_metricConjPoissonKernel hG hx

/-- **[BDKD07b, §3], p. 449**: `𝒞_g[f] = C_g ∗ f` is `g`-monogenic in `ℝ^{m+1}_±`. -/
theorem section_3_cauchy_monogenic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : Continuous fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricMonogenicOn Gt (metricCauchyIntegral Gt f) (offHyperplane m) :=
  metricMonogenicOn_metricCauchyIntegral hG hf hfc

/-- **[BDKD07b, §3], p. 449**: `𝒫_g[f] = P_g ∗ f` is `g`-harmonic in `ℝ^{m+1}_±`. -/
theorem section_3_poisson_transform_harmonic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricHarmonicOn Gt (metricPoissonTransform Gt f) (offHyperplane m) :=
  metricHarmonicOn_metricPoissonTransform hG hf hfc

/-- **[BDKD07b, §3], p. 449**: `𝒬_g[f] = Q_g ∗ f` is `g`-harmonic in `ℝ^{m+1}_±`. -/
theorem section_3_conj_poisson_transform_harmonic {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricHarmonicOn Gt (metricConjPoissonTransform Gt f) (offHyperplane m) :=
  metricHarmonicOn_metricConjPoissonTransform hG hf hfc

/-- **[BDKD07b, §3], p. 449**: `𝒞_g[f] = (ē₀e⁰/2) 𝒫_g[f] + (ē⁰/2) 𝒬_g[f]` in `ℝ^{m+1}_±`. -/
theorem section_3_transform_split {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : Continuous fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) {x : EuclideanPoint (m + 1)}
    (hx : x ∈ offHyperplane m) :
    metricCauchyIntegral Gt f x =
      (1 / 2 : ℝ) • (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 *
          metricPoissonTransform Gt f x +
        cliffordConj (metricDualBasis Gt 0) * metricConjPoissonTransform Gt f x) :=
  metricCauchyIntegral_eq_split hG hf hfc hx

/-- **[BDKD07b, §3], p. 449**: `lim_{x⁰→0+} P_g(x⁰, x̲) = δ(x̲)/√det G̃`. -/
theorem section_3_poisson_limit {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricPoissonKernel Gt (Fin.cons t y) * φ y) (𝓝[>] 0)
      (𝓝 (φ 0 / √Gt.det)) :=
  tendsto_integral_metricPoissonKernel_mul hG hφ hc

/-- **[BDKD07b, §3], p. 449**: the principal value `H_g = √det G̃ (2/a_{m+1}) Pv x̲̄/|x̲|^{m+1}`
exists, in the frame `e_{k+1}`. -/
theorem section_3_hilbert_kernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ z in metricOuter Gt ε, φ z • 𝔈 (metricHilbertKernel Gt z)) (𝓝[>] 0)
        (𝓝 (𝔈 (metricHilbertPairing Gt φ))) ∧
      𝔈 (metricHilbertPairing Gt φ) = ∑ k : Fin m, (√Gt.det * -(2 / sphereArea (m + 1)) *
        metricConjPoissonLimit (spatialBlock Gt) k φ) • 𝔈 (metricBasis Gt k.succ) :=
  tendsto_metricHilbertPairing hG hφ hc

/-- **[BDKD07b, §3], p. 449**, corrected: `lim_{x⁰→0+} Q_g(x⁰, x̲) = (H_g + w δ)/√det G̃`
(the printed `H_g/√det G̃` is `section_3_conj_poisson_limit_printed`). -/
theorem section_3_conj_poisson_limit {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, φ y • 𝔈 (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[>] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertPairing Gt φ + φ 0 • metricShiftVector Gt)))) :=
  tendsto_integral_metricConjPoissonKernel_mul hG hφ hc

/-- **[BDKD07b, §3], p. 449**: `lim_{x⁰→0+} 𝒫_g[f] = f/√det G̃`. -/
theorem section_3_poisson_transform_limit {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricPoissonTransform Gt f (Fin.cons t x))) (𝓝[>] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • f x))) :=
  tendsto_metricPoissonTransform hG hf hfc x

/-- **[BDKD07b, §3], p. 449**, corrected: `lim_{x⁰→0±} 𝒬_g[f] = (H_g ∗ f ± w f)/√det G̃` (the
printed `H_g ∗ f/√det G̃` is `section_3_conj_poisson_transform_limit_printed`). -/
theorem section_3_conj_poisson_transform_limit {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricConjPoissonTransform Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertConv Gt f x + metricShiftVector Gt * f x)))) ∧
      Tendsto (fun t => 𝔈 (metricConjPoissonTransform Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertConv Gt f x - metricShiftVector Gt * f x)))) :=
  tendsto_metricConjPoissonTransform hG hf hfc x

/-- **[BDKD07b, §3], p. 449**: the identity behind the corrected limits,
`ē₀e⁰ + ē⁰w = 1`. -/
theorem section_3_identity {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 +
      cliffordConj (metricDualBasis Gt 0) * metricShiftVector Gt = 1 :=
  metricCauchyRiemann_identity hG

/-- **[BDKD07b, §3], p. 450**: `lim_{x⁰→0−} P_g(x⁰, x̲) = −δ(x̲)/√det G̃`. -/
theorem section_3_poisson_limit_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricPoissonKernel Gt (Fin.cons t y) * φ y) (𝓝[<] 0)
      (𝓝 (-(φ 0 / √Gt.det))) :=
  tendsto_integral_metricPoissonKernel_mul_neg hG hφ hc

/-- **[BDKD07b, §3], p. 450**: `lim_{x⁰→0−} Q_g(x⁰, x̲) = (H_g − w δ)/√det G̃`. -/
theorem section_3_conj_poisson_limit_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, φ y • 𝔈 (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[<] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertPairing Gt φ - φ 0 • metricShiftVector Gt)))) :=
  tendsto_integral_metricConjPoissonKernel_mul_neg hG hφ hc

/-- **[BDKD07b, §3], p. 450**: `lim_{x⁰→0−} 𝒫_g[f] = −f/√det G̃`. -/
theorem section_3_poisson_transform_limit_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricPoissonTransform Gt f (Fin.cons t x))) (𝓝[<] 0)
      (𝓝 (𝔈 (-((√Gt.det)⁻¹ • f x)))) :=
  tendsto_metricPoissonTransform_neg hG hf hfc x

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
          (-((1 / 2 : ℝ) • f x) + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) :=
  tendsto_metricCauchyIntegral hG hf hfc x

/-- **[BDKD07b, §4], p. 450**: for `g₀₁ = ⋯ = g₀ₘ = 0` (the case of [Felsberg]), `ē₀e⁰ = 1`. -/
theorem section_4_felsberg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (hu : mixedRow Gt = 0) : cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 = 1 :=
  cliffordConj_metricBasis_mul_metricDualBasis_of_mixedRow_eq_zero hG hu

/-- **[BDKD07b, §4], p. 450**: `ℱ_g[f](x̲) = ℱ[f](Gx̲)`, `G` being symmetric. -/
theorem section_4_fourier {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian)
    (f : EuclideanPoint m → ℂ) (x : EuclideanPoint m) :
    metricFourier G f x = euclidFourier f (G *ᵥ x) :=
  metricFourier_eq hG f x

/-- **[BDKD07b, §4, (P1)], p. 450**: `𝓗_g` is translation invariant. -/
theorem property_1 (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) (s x : EuclideanPoint m) :
    metricHilbertTransform Gt (fun y => f (y - s)) x = metricHilbertTransform Gt f (x - s) :=
  metricHilbertTransform_comp_sub Gt f s x

/-- **[BDKD07b, §4, (P2)], p. 451**: `𝓗_g` is dilation invariant. -/
theorem property_2 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) {a : ℝ} (ha : 0 < a) (x : EuclideanPoint m) :
    metricHilbertTransform Gt (fun y => f (a • y)) x = metricHilbertTransform Gt f (a • x) :=
  metricHilbertTransform_comp_smul hG hf hfc ha x

/-- **[BDKD07b, §4, (P2)], p. 451**: the kernel `H_g` is a homogeneous distribution of degree
`−m`. -/
theorem property_2_homogeneous {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {a : ℝ}
    (ha : 0 < a) : metricHilbertPairing Gt (fun z => φ (a⁻¹ • z)) = metricHilbertPairing Gt φ :=
  metricHilbertPairing_comp_smul hG hφ hc ha

/-- **[BDKD07b, §4, (P3)], p. 451**: `𝓗_g` is a bounded operator on `L₂(ℝᵐ)`. -/
theorem property_3 (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (F : CliffordFrameL2 m) :
    ‖metricHilbertL2 Gt F‖ ≤ ‖metricHilbertL2 Gt‖ * ‖F‖ :=
  norm_metricHilbertL2_le Gt F

/-- **[BDKD07b, §4, (P3)], p. 451**: on test functions, `𝓗_g` on `L₂(ℝᵐ)` is the principal value
transform `𝓗_g[f] = ē⁰ H_g ∗ f`. -/
theorem property_3_principal_value (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ ∞ fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (A : Finset (Fin (m + 1))) :
    ((metricHilbertL2 Gt (cliffordTestL2 hf hfc)).ofLp A : EuclideanSpace ℝ (Fin m) → ℂ)
      =ᵐ[volume] fun y =>
        ((𝔈 (metricHilbertTransform Gt f (euclideanSpaceEquiv m y)) A : ℝ) : ℂ) :=
  metricHilbertL2_cliffordTestL2 hm hG hf hfc A

/-- **[BDKD07b, §4, (4)], p. 451**: the Fourier symbol
`ℱ_g[H_g](x̲) = √(det G̃/det G) i x̲/|x̲|`. -/
theorem equation_4 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (x : EuclideanPoint m) :
    metricHilbertSymbol Gt (WithLp.toLp 2 (spatialBlock Gt *ᵥ x)) =
      (√(Gt.det / (spatialBlock Gt).det) / √(metricSq (spatialBlock Gt) x)) •
        (Complex.I ⊗ₜ[ℝ] metricVector Gt (Fin.cons 0 x)) :=
  metricHilbertSymbol_eq hG x

/-- **[BDKD07b, §4, (P4)], p. 451**: `(𝓗_g)² = g⁰⁰ (det G̃/det G) 𝟏`. -/
theorem property_4 (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (F : CliffordFrameL2 m) :
    metricHilbertL2 Gt (metricHilbertL2 Gt F) =
      ((Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) : ℝ) : ℂ) • F :=
  metricHilbertL2_sq hm hG F

/-- **[BDKD07b, §4, (P4)], p. 451**: the metric related constant is
`g⁰⁰ det G̃/det G = 1`. -/
theorem property_4_constant {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) = 1 :=
  inv_zero_zero_mul_det_div hG

/-- **[BDKD07b, §4, (P5)], p. 451**: `𝓗_g` is selfadjoint. -/
theorem property_5 (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (F F' : CliffordFrameL2 m) : ⟪metricHilbertL2 Gt F, F'⟫ = ⟪F, metricHilbertL2 Gt F'⟫ :=
  inner_metricHilbertL2 hm hG F F'

/-- **[BDKD07b, §4, (P6)], p. 451**: `𝓗_g` arises from the non-tangential boundary values of
`𝒞_g`, as in (3) (corrected). -/
theorem property_6 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) ∧
      Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ •
          (-((1 / 2 : ℝ) • f x) + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) :=
  tendsto_metricCauchyIntegral hG hf hfc x

/-- **[BDKD07b, §4], p. 451**: the factorization `G = BᵀB`. -/
theorem section_4_factorization {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (metricFactor G)ᵀ * metricFactor G = G :=
  metricFactor_transpose_mul_self hG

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
            F :=
  metricHilbertL2_unitary hm hG

/-! ## §5: Concluding remark ([BDKD07b, §5], pp. 451–452) -/

/-- **[BDKD07b, §5], p. 452**: `det G̃ = det G (g₀₀ − uᵀG⁻¹u)`. -/
theorem section_5_det {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    Gt.det = (spatialBlock Gt).det * schurComplement Gt :=
  det_eq_det_mul_schurComplement hG

/-- **[BDKD07b, §5], p. 452**: given `G` and `det G̃`, the equation
`g₀₀ − uᵀG⁻¹u = det G̃/det G` has the two solutions `(det G̃/det G, 0)` and
`(det G̃/det G + (G⁻¹)₁₁, (1, 0, …, 0))`. -/
theorem section_5_two_solutions (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (d : ℝ) :
    schurComplement (blockMetric (d / G.det) 0 G) = d / G.det ∧
      schurComplement (blockMetric (d / G.det + G⁻¹ 0 0) (Pi.single 0 1) G) = d / G.det ∧
      blockMetric (d / G.det) 0 G ≠ blockMetric (d / G.det + G⁻¹ 0 0) (Pi.single 0 1) G :=
  schurComplement_two_solutions G d

/-- **[BDKD07b, §5], p. 452**: the Hilbert transform does not determine the mother metric: every
`(g₀₀, u)` with `g₀₀ − uᵀG⁻¹u = c²/det G` gives a metric `G̃` on `ℝ^{m+1}` with the Hilbert kernel
`c (2/a_{m+1}) x̲̄/|x̲|_G^{m+1}`. -/
theorem section_5_mother_metric {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {c : ℝ}
    (hc : 0 < c) {g₀₀ : ℝ} {u : Fin m → ℝ} (h : g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) = c ^ 2 / G.det) :
    (blockMetric g₀₀ u G).PosDef ∧ √(blockMetric g₀₀ u G).det = c ∧
      spatialBlock (blockMetric g₀₀ u G) = G ∧ ∀ z : EuclideanPoint m,
        metricHilbertKernel (blockMetric g₀₀ u G) z = c • ((2 / sphereArea (m + 1) *
          metricSq G z ^ (-((m : ℝ) + 1) / 2)) •
            cliffordConj (metricVector (blockMetric g₀₀ u G) (Fin.cons 0 z))) :=
  metricHilbertKernel_blockMetric hG hc h

/-! ## Errata: the printed forms that fail -/

/-- **[BDKD07b, §2], p. 448**, as printed: "`∂_g E_g = δ`" fails for `G̃ = 4·𝟏`; it is
`δ/√det G̃` (`section_2_fundamental_solution`). -/
theorem section_2_fundamental_solution_printed {n : ℕ} (hn : 0 < n) :
    ∃ Gt : Matrix (Fin n) (Fin n) ℝ, Gt.PosDef ∧
      metricDistributionalDirac Gt (cliffordOfFun (metricFundamentalSolution Gt)) ≠
        cliffordDelta n :=
  exists_metricDistributionalDirac_metricFundamentalSolution_ne hn

/-- **[BDKD07b, §2], p. 448**, as printed: "`Δ_g F_g = δ`" fails for `G̃ = 4·𝟏`, `n ≥ 3`; it is
`δ/√det G̃` (`section_2_laplace_fundamental`). -/
theorem section_2_laplace_fundamental_printed {n : ℕ} (hn : 3 ≤ n) :
    ∃ Gt : Matrix (Fin n) (Fin n) ℝ, Gt.PosDef ∧ ∃ φ : EuclideanPoint n → ℝ, ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧ ∫ x, metricNewtonKernel Gt x * metricLaplacianReal Gt φ x ≠ φ 0 :=
  exists_integral_metricNewtonKernel_mul_metricLaplacian_ne hn

/-- **[BDKD07b, §2], p. 448**, as printed: "`D_g C_g = ē₀e⁰δ`" fails for `G̃ = 4·𝟏`; it is
`ē₀e⁰δ/√det G̃` (`section_2_cauchy_riemann_kernel`). -/
theorem section_2_cauchy_riemann_kernel_printed :
    ∃ Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Gt.PosDef ∧ ∃ φ : 𝓓(euclideanOpens (m + 1), ℝ),
      metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ ≠
        φ 0 • 𝔈 (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0) :=
  exists_metricDistributionalCauchyRiemann_metricCauchyKernel_ne

/-- **[BDKD07b, §3], p. 449**, as printed: "`lim_{x⁰→0+} Q_g = H_g/√det G̃`" fails, `m ≥ 1`: the
term `w δ/√det G̃` is missing (`section_3_conj_poisson_limit`). -/
theorem section_3_conj_poisson_limit_printed :
    ¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ φ : EuclideanPoint (m + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun t => ∫ y, φ y • euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1)
            ((√Gt.det)⁻¹ • metricHilbertPairing Gt φ))) :=
  not_tendsto_integral_metricConjPoissonKernel_printed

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
            ((√Gt.det)⁻¹ • metricHilbertConv Gt f x))) :=
  not_tendsto_metricConjPoissonTransform_printed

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
              (1 / 2 : ℝ) • metricHilbertTransform Gt f x))))) :=
  not_tendsto_metricCauchyIntegral_printed

end CliffordAnalysis.BDKD07b
