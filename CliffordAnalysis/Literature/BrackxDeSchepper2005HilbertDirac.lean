/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HilbertDiracBoundary
public import CliffordAnalysis.Hardy.DiracEigenHardyModes
public import CliffordAnalysis.Harmonic.MonogenicModule
public import ClassicalAnalysis.PotentialTheory.DiracPowerFundamental

/-!
# [BDeS05]: Hilbert–Dirac operators in Clifford analysis

F. Brackx and H. De Schepper, "Hilbert–Dirac operators in Clifford analysis," *Chinese Annals of
Mathematics, Series B* 26(1), 2005, 1–14, doi:10.1142/S0252959905000026 (zbMATH 1070.30023;
manuscript received May 12, 2004).  Read in a scan of the journal print, whose pages 1–14 are the
printed ones cited here.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `R_{0,m}`, `eⱼ² = −1`, the Dirac operator
`∂ = ∑ⱼ eⱼ∂ⱼ` on `ℝ^m`, `x = rω`, `a_m = 2π^{m/2}/Γ(m/2)` the area of `S^{m−1}`
(`(sphereMeasure m).real univ`), the Cauchy–Riemann operator `D = ∂_{x₀} + ∂` of `ℝ^{m+1}` (the
library's CK model: `Cl_{0,m}`-valued functions of `(x₀, x)`), and the distributions
`T_λ = Fp r^λ`, `U_λ = Fp r^λ ω` of [BDS04] (`radialFinitePart m λ`, `radialFinitePartCoord m j λ`),
normalized in §3 as `T*_λ` and `U*_λ` (on real test functions `normalizedRadialT m λ`, the
coordinates `normalizedRadialUCoord m j λ`, `ClassicalAnalysis/NormalizedRadial/Distributions.lean`; as
tempered distributions `tStar V λ`, `uStar V v λ` of [BDeS04b]), with
`T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡδ` and
`U*_{−m−2l−1} = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂^{2l+1}δ`.  Test functions `φ` are real, smooth
with compact support; a distribution `T` acts by `⟨∂ⱼT, φ⟩ = −⟨T, ∂ⱼφ⟩` (`coordDeriv j φ`),
`⟨(−Δ)ˡδ, φ⟩ = (−1)ˡΔˡφ(0)` (`hessianTrace`), `⟨∂^{2l+1}δ, φ⟩ⱼ = −(−1)ˡ∂ⱼΔˡφ(0)`, and a vector-valued
distribution through its coordinates; `∂U = U∂` has scalar part `∑ⱼ⟨U, ∂ⱼφ⟩ⱼ` and bivector part
`⟨U, ∂ⱼφ⟩ₖ − ⟨U, ∂ₖφ⟩ⱼ`, `xU` the scalar part `−∑ⱼ⟨U, xⱼφ⟩ⱼ`.  The Hilbert kernel is
`𝓗 = (2/a_{m+1}) Pv ω̄/r^m` (`hilbertKernel`), the Cauchy kernel
`E(x₀, x) = (1/a_{m+1}) (x₀ − x)/|x₀ + x|^{m+1}` (`cauchyKernelE`), `E^{(p)} = E∂ᵖ`
(`cauchyKernelDiracPow`); Clifford-valued integrals are taken in the coordinates
`euclideanCliffordCoordinateEquiv`.  The Fourier transform is `𝓕[f](y) = ∫ f(x)e^{−2πi⟨x, y⟩} dx`,
as in the paper and in mathlib.

Where the formal statement departs from the paper:

* §3 and Lemma 3.1 are stated for the tempered `T*_λ`, `U*_λ` of [BDeS04b] (`tStar`, `uStar`,
  `ClassicalAnalysis/NormalizedRadial/Fourier.lean`), every complex `λ`, on an `m`-dimensional
  Euclidean space `V` (`m = finrank ℝ V`), `U*` and the products with `x` and `∂` in a direction or in
  an orthonormal basis; "two entire mappings `λ ↦ T*_λ, U*_λ`" (p. 4) on each Schwartz function; the
  real-test-function `T*_λ`, `U*_λ` (`normalizedRadialT`, `normalizedRadialUCoord`) on which §4 runs are
  shown to be the same distributions, every real `λ` (`section_3_T`, `section_3_U`);
* the Fourier statements of §5 and Table 1 are stated on Schwartz functions, `K ∗ f` as
  `temperedConvolve K f`, "`𝓕[K ∗ f] = σ𝓕[f]`" as `K ∗ f = 𝓕⁻[σ𝓕[f]]`, `𝓗` and `𝓗∂` by their
  tempered kernels `−Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}` and `2πΓ((m + 1)/2)/π^{(m+1)/2} T*_{−m−1}`,
  `∂^{2k} = (−Δ)ᵏ`, `∂^{2k+1}` in a coordinate; `H² = 1` and `𝓗 ∗ 𝓗 = δ` (p. 10) on the symbol,
  `(iω)² = 1` in `ℂ ⊗ ℝ_{0,m}`;
* the Fourier forms of `E^{(p)}(0±)` (p. 8) are stated part by part, `⟨K, 𝓕φ⟩` for the kernels
  `∂ᵖδ` and `𝓗∂ᵖ` of `E^{(p)}(0±) = ±½∂ᵖδ + ½𝓗∂ᵖ`;
* the Plemelj–Sokhotski formula (p. 6) and Proposition 4.3 are stated for Clifford-valued test
  functions `f` (the paper: `f ∈ L₂`, with the Hardy spaces `H²(ℝ^{m+1}_±)` and non-tangential `L₂`
  limits, from [8, 10, 14]), as the limits `x₀ → 0±` at each point; `C^{(p)}[f] = E^{(p)} ∗ f` is
  read as `C[∂ᵖf]`, the paper's computation on p. 8; `H[∂f] = ∂H[f]` (p. 7) for Clifford-valued test
  functions, `H[f]` the principal value (`hilbertTransform`);
* `E(0±, x) = ±½δ + ½𝓗` (p. 5) and Proposition 4.1 are stated on Clifford-valued test functions
  `Ψ`, `Ψ = (−1)ᵖ∂ᵖφ` for `⟨E(x₀, ·)∂ᵖ, φ⟩`, with the principal value `⟨𝓗, Ψ⟩` shown to exist;
  Corollaries 4.1–4.2 the same with `P_{x₀} = E(x₀, ·) − E(−x₀, ·)`, `Q_{x₀} = E(x₀, ·) + E(−x₀, ·)`,
  their cases `p = 1` in coordinates;
* Proposition 4.2's kernels `𝓗∂^{2k+1}` and `𝓗∂^{2k}` are stated as `⟨𝓗, (−1)ᵏ∂ⱼΔᵏφ⟩` summed and
  `⟨𝓗, (−1)ᵏΔᵏφ⟩ⱼ`, `𝓗 = −(2/a_{m+1})U*_{−m}`; the two parts of `E^{(p)}(0±)` on p. 7 separately;
* the identification of `𝓗` with `−Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}` (p. 5) uses [BDS04, §6.2],
  `Pv ω̄/r^m = −U_{−m}`; `(−Δ)^{1/2}` (p. 4) is stated for its kernel;
* §6: Riesz's `R_α` is `rieszStar` of [BDeS04b], compared with `Fp r^{α−m}` on real test functions,
  `α ≠ −2l`; Horváth's `N⃗_α` in each direction as `−∇⃗R_{α+1}`, `α ≠ m − 1`; `𝓕[R_α] = (2πρ)^{−α}`,
  `α < m`, in the paper's Fourier transform; the printed `(2π)^{−m}ρ^{−α}` is read with Riesz's
  transform `F′[f](y) = (2π)^{−m}∫ f(x)e^{−i⟨x, y⟩} dx`, for which it holds
  (`section_6_riesz_fourier_riesz`); `Λ` is stated for `m ≥ 2`.

Not stated:

* the definitions: the Riesz potential `I^γ` and `H_m(γ)` (§1), the Clifford algebra and the Dirac
  and Cauchy–Riemann operators (§2, apart from the facts recalled below), `T*_λ`, `U*_λ`, the Riesz
  potentials `𝒫_T^γ`, `𝒫_U^γ`, the powers `(−Δ)^β` and `∂^α` (§3, from [11] and [9]), `H[f]` and
  `C[f]` (§4.1), `E^{(p)}` (§4.2), the Hilbert–Dirac operator `H∂`, the Clifford–Heaviside functions
  (their relations are stated), Riesz's `R_{m+2l}` with `A_{m,l}`, the Riesz transforms (§6);
* background the paper cites: the `L₂`-boundedness of `H` [1], the Hardy-space and non-tangential
  `L₂` statements of p. 6 and Proposition 4.3 [8, 10, 14], hence Corollary 4.3 (Sobolev
  boundedness); the one-dimensional `1/(x ± i0)^p` and their transforms (p. 8); Riesz's
  `R_α ∗ R_β = R_{α+β}` [15], Horváth's `N⃗_α ∗ N⃗_β = −R_{α+β}`, `∇⃗∘N⃗_1 = δ` [12],
  `N⃗_0 ∗ N⃗_0 = −δ` [13], `Λ ∗ Λ = −Δ` [6];
* commentary: the formal division `∂/(−Δ)^{1/2} = H` and the reading of symbols in §5, the remarks
  after Table 1 (bounded and homogeneous symbols), "Fourier transform is a bijection in the family",
  the poles of `R_α`, the history of §6.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDeS05]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ContDiff Distributions SchwartzMap FourierTransform InnerProductSpace LineDeriv
open scoped Laplacian

open ClassicalAnalysis

namespace CliffordAnalysis.BDeS05

/-! ### §2: Clifford analysis -/

/-- **[BDeS05, §2], p. 2**: for a vector `x`, `x² = x • x = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeS05, §2], p. 2**: `x • y = −⟨x, y⟩ = ½(xy + yx)`: `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDeS05, §2], p. 2**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDeS05, §2], p. 3**: `(∂f)‾ = f̄∂̄ = −f̄∂`, so `f` is left monogenic iff `f̄` is right
monogenic. -/
theorem section_2_conj_dirac {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) :=
  smoothRightDirac_cliffordConj hf

/-- **[BDeS05, §2], p. 3**: the Dirac operator factorizes the Laplace operator, `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeS05, §2], p. 3**: a monogenic function in `Ω` is harmonic. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDeS05, §2], p. 3**: `E_m(x) = (1/a_m) x̄/|x|^m` is the fundamental solution of `∂`. -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m :=
  distributionalDirac_cliffordOfFun_fundamentalSolution hm

/-! ### §3: the distributions `T*_λ` and `U*_λ` -/

/-- **[BDeS05, Lemma 3.1 (i)], p. 4**: `xT*_λ = (λ + m)/(2π) U*_{λ+1}`, every complex `λ`, in the
direction `v`. -/
theorem lemma_3_1_i_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (s : ℂ) :
    innerCoordMul V v (tStar V s) = ((s + Module.finrank ℝ V) / (2 * π)) • uStar V v (s + 1) :=
  innerCoordMul_tStar v s

/-- **[BDeS05, Lemma 3.1 (i)], p. 4**: `xU*_λ = U*_λx = −T*_{λ+1}`, every complex `λ`, the scalar
part in an orthonormal basis: `∑ᵢ xᵢU*_{λ,i} = T*_{λ+1}`. -/
theorem lemma_3_1_i_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (uStar V (b i) s) = tStar V (s + 1) :=
  sum_innerCoordMul_uStar b s

/-- **[BDeS05, Lemma 3.1 (i)], p. 4**: `xU*_λ = U*_λx` is scalar, its bivector part vanishing:
`⟨x, u⟩U*_{λ,v} = ⟨x, v⟩U*_{λ,u}`. -/
theorem lemma_3_1_i_U_bivector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (u v : V) (s : ℂ) :
    innerCoordMul V u (uStar V v s) = innerCoordMul V v (uStar V u s) :=
  innerCoordMul_uStar_comm u v s

/-- **[BDeS05, Lemma 3.1 (ii)], p. 4**: `∂T*_λ = λU*_{λ−1}`, every complex `λ`, in the direction
`v`. -/
theorem lemma_3_1_ii_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (s : ℂ) :
    ∂_{v} (tStar V s) = s • uStar V v (s - 1) :=
  lineDerivOp_tStar v s

/-- **[BDeS05, Lemma 3.1 (ii)], p. 4**: `∂U*_λ = U*_λ∂ = −2πT*_{λ−1}`, every complex `λ`, the scalar
part in an orthonormal basis: `∑ᵢ ∂ᵢU*_{λ,i} = 2πT*_{λ−1}`. -/
theorem lemma_3_1_ii_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, ∂_{b i} (uStar V (b i) s) = (2 * π : ℂ) • tStar V (s - 1) :=
  sum_lineDerivOp_uStar b s

/-- **[BDeS05, Lemma 3.1 (ii)], p. 4**: `∂U*_λ = U*_λ∂` is scalar, its bivector part vanishing:
`∂_u U*_{λ,v} = ∂_v U*_{λ,u}`. -/
theorem lemma_3_1_ii_U_bivector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (u v : V) (s : ℂ) :
    ∂_{u} (uStar V v s) = ∂_{v} (uStar V u s) :=
  lineDerivOp_uStar_comm u v s

/-- **[BDeS05, Lemma 3.1 (iii)], p. 4**: `𝓕[T*_λ] = T*_{−λ−m}`, every complex `λ`. -/
theorem lemma_3_1_iii_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (s : ℂ) :
    𝓕 (tStar V s) = tStar V (-s - Module.finrank ℝ V) :=
  fourier_tStar s

/-- **[BDeS05, Lemma 3.1 (iii)], p. 4**: `𝓕[U*_λ] = −iU*_{−λ−m}`, every complex `λ`, in the
direction `v`. -/
theorem lemma_3_1_iii_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (s : ℂ) :
    𝓕 (uStar V v s) = (-Complex.I) • uStar V v (-s - Module.finrank ℝ V) :=
  fourier_uStar v s

/-- **[BDeS05, §3], p. 4**: `λ ↦ T*_λ` is entire, on each Schwartz function. -/
theorem section_3_entire_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun s => tStar V s φ) :=
  differentiable_tStar φ

/-- **[BDeS05, §3], p. 4**: `λ ↦ U*_λ` is entire, on each Schwartz function, in the direction `v`. -/
theorem section_3_entire_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun s => uStar V v s φ) :=
  differentiable_uStar v φ

/-- **[BDeS05, §3], pp. 3–4**: `T*_λ` on real test functions, the normalized `Fp r^λ` off
`λ = −m − 2l` and `π^{m/2−l}/(2^{2l}Γ(m/2 + l))(−Δ)ˡδ` at it, is the tempered `T*_λ`, every real
`λ`. -/
theorem section_3_T {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (s : ℝ) :
    (normalizedRadialT m s φ : ℂ) = tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs) :=
  normalizedRadialT_eq_tStar hm hφ hcs s

/-- **[BDeS05, §3], p. 4**: `U*_λ` on real test functions, the normalized `Fp r^λω` off
`λ = −m − 2l − 1` and `−π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1))∂^{2l+1}δ` at it, is the tempered `U*_λ`,
every real `λ`, coordinate `j`. -/
theorem section_3_U {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (s : ℝ) :
    (normalizedRadialUCoord m j s φ : ℂ) =
      uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs) :=
  normalizedRadialUCoord_eq_uStar hm hφ hcs j s

/-- **[BDeS05, §3], p. 4**: the square root of the negative Laplacian,
`(−Δ)^{1/2} = 2^{2β}Γ(m/2 + β)/π^{m/2−β} T*_{−m−2β}∗` at `β = 1/2`, is
`(4π/a_{m+1})T*_{−m−1}∗ = −Γ((m + 1)/2)/π^{(m+1)/2} Fp 1/r^{m+1}∗`, its kernel on test functions. -/
theorem section_3_sqrt_laplacian {m : ℕ} (φ : EuclideanPoint m → ℝ) :
    (2 : ℝ) ^ (2 * (1 / 2 : ℝ)) * Gamma ((m : ℝ) / 2 + 1 / 2) / π ^ ((m : ℝ) / 2 - 1 / 2) *
        normalizedRadialT m (-(m : ℝ) - 2 * (1 / 2)) φ =
      4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ ∧
    4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ =
      -(Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) * radialFinitePart m (-(m : ℝ) - 1) φ :=
  sqrt_neg_laplacian_kernel φ

/-! ### §4.1: the Hilbert kernel and the Cauchy kernel -/

/-- **[BDeS05, §4.1], p. 5**: `𝓗 = (2/a_{m+1}) Pv ω̄/r^m = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`, in
coordinates, `⟨Pv ω̄/r^m, φ⟩ⱼ = −⟨U_{−m}, φ⟩ⱼ`. -/
theorem section_4_1_hilbert_kernel {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ)) φ =
      -(Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
        normalizedRadialUCoord m j (-(m : ℝ)) φ :=
  hilbertKernel_eq_normalizedRadialUCoord j φ

/-- **[BDeS05, §4.1], p. 5**: `⟨𝓗, ψ⟩ = lim_{ε→0+} ∫_{|x|>ε} 𝓗(x)ψ(x) dV(x)` on a real test function
is `−(2/a_{m+1}) ∑ⱼ⟨U_{−m}, ψ⟩ⱼ eⱼ`, `𝓗 = (2/a_{m+1}) Pv ω̄/r^m`. -/
theorem section_4_1_hilbert_principal_value {m : ℕ} (hm : 1 ≤ m) {ψ : EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm x},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m x * (ψ x • (1 : EuclideanCliffordAlgebra m))))
      (𝓝[>] 0)
      (𝓝 (∑ j, (2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ)) ψ) •
          euclideanCliffordCoordinateEquiv m
            (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j)))) :=
  tendsto_hilbertKernel_pairing_scalar hm hψ hcs

/-- **[BDeS05, §4.1], p. 5**: `E(0±, x) = lim_{x₀→0±} E(x₀, x) = ±½δ(x) + ½𝓗(x)`, on a
Clifford-valued test function `Ψ`, the principal value `⟨𝓗, Ψ⟩` existing. -/
theorem section_4_1_cauchy_kernel_limits {m : ℕ} (hm : 1 ≤ m)
    {Ψ : EuclideanPoint m → EuclideanCliffordAlgebra m} (hΨ : CliffordSmooth Ψ)
    (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm x},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m x * Ψ x)) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x) * Ψ x))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (Ψ 0) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x) * Ψ x))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (Ψ 0) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyKernel_pairing hm hΨ hΨc

/-- **[BDeS05, §4.1], pp. 5–6**: the Poisson kernel `𝒫_{x₀} = (1/a_{m+1}) 2x₀/|x₀ + x|^{m+1}` and its
conjugate `𝒬_{x₀} = (1/a_{m+1}) 2x̄/|x₀ + x|^{m+1}`: `lim_{x₀→0±} 𝒫_{x₀} = ±δ`,
`lim_{x₀→0±} 𝒬_{x₀} = (2/a_{m+1}) Pv ω̄/r^m = 𝓗`, on a Clifford-valued test function. -/
theorem section_4_1_poisson_limits {m : ℕ} (hm : 1 ≤ m)
    {Ψ : EuclideanPoint m → EuclideanCliffordAlgebra m} (hΨ : CliffordSmooth Ψ)
    (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm x},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m x * Ψ x)) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, (((sphereMeasure (m + 1)).real univ)⁻¹ *
          (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
            euclideanCliffordCoordinateEquiv m (Ψ x))
        (𝓝[>] 0) (𝓝 (euclideanCliffordCoordinateEquiv m (Ψ 0))) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, (((sphereMeasure (m + 1)).real univ)⁻¹ *
          (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
            euclideanCliffordCoordinateEquiv m (Ψ x))
        (𝓝[<] 0) (𝓝 (-euclideanCliffordCoordinateEquiv m (Ψ 0))) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m
          ((((sphereMeasure (m + 1)).real univ)⁻¹ *
            (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
              -CliffordAlgebra.ι (euclideanQuadraticForm m) x * Ψ x))
        (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m
          ((((sphereMeasure (m + 1)).real univ)⁻¹ *
            (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
              -CliffordAlgebra.ι (euclideanQuadraticForm m) x * Ψ x))
        (𝓝[<] 0) (𝓝 h) :=
  tendsto_poisson_pairing hm hΨ hΨc

/-- **[BDeS05, §4.1], p. 6**: the Plemelj–Sokhotski formula, for a Clifford-valued test function
`f`: `C^±[f](x) = lim_{x₀→0±} C[f](x₀, x) = ±½f(x) + ½H[f](x)`, `C[f](x₀, x) = ∫ E(x₀, x − y)f(y) dV(y)`,
`H[f](x) = (2/a_{m+1}) Pv ∫ ū/|u|^{m+1} f(x − u) dV(u)`. -/
theorem section_4_1_plemelj {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyTransform_plemelj hm hf hfc x

/-- **[BDeS05, §4.1], p. 6**: `H[f](x) = (2/a_{m+1}) Pv ∫ ū/|u|^{m+1} f(x − u) dV(u)` exists, for a
Clifford-valued test function `f` (`hilbertTransform`). -/
theorem section_4_1_hilbert_transform {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv m (hilbertTransform m f x))) :=
  tendsto_hilbertTransform hm hf hfc x

/-- **[BDeS05, §4.2], p. 7**: `H` and `∂` commute, `H[∂f] = ∂H[f]`, for a Clifford-valued test
function `f`. -/
theorem section_4_2_hilbert_dirac_commute {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (hfc : HasCompactSupport (cliffordCoordinates f)) :
    smoothDirac (hilbertTransform m f) = hilbertTransform m (smoothDirac f) :=
  smoothDirac_hilbertTransform hm hf hfc

/-! ### §4.2: natural powers of the Dirac operator -/

/-- **[BDeS05, §4.2], p. 6**: in `ℝ^{m+1} ∖ {0}` each `(p)`-Cauchy kernel `E^{(p)} = E∂ᵖ` is left
monogenic w.r.t. `∂_{x₀} + ∂`. -/
theorem section_4_2_monogenic {m : ℕ} (p : ℕ) :
    SmoothCKMonogenicOnNhd (cauchyKernelDiracPow m p) {y | y ≠ 0} :=
  smoothCKMonogenicOnNhd_cauchyKernelDiracPow p

/-- **[BDeS05, §4.2], p. 6**: in distributional sense `(∂_{x₀} + ∂)E^{(p)} = ∂ᵖδ`, `E^{(p)} = E∂ᵖ`
with `∂` acting from the right on distributions in `ℝ^{m+1}`. -/
theorem section_4_2_fundamental {m : ℕ} (p : ℕ) :
    ckDistributionalDirac m ((ckDistributionalSpatialRightDirac m)^[p]
        (ckOfFun (ckFundamentalSolution m))) =
      (ckDistributionalSpatialRightDirac m)^[p] (ckDelta m) :=
  ckDistributionalDirac_cauchyKernelDiracPow p

/-- **[BDeS05, Proposition 4.1], p. 6**: `E^{(p)}(0±, x) = lim_{x₀→0±} E^{(p)}(x₀, x) =
±½∂ᵖδ(x) + ½𝓗∂ᵖ(x)`, on a real test function: `⟨E(x₀, ·)∂ᵖ, φ⟩ = (−1)ᵖ⟨E(x₀, ·), ∂ᵖφ⟩`,
`⟨∂ᵖδ, φ⟩ = (−1)ᵖ∂ᵖφ(0)`, `⟨𝓗∂ᵖ, φ⟩ = (−1)ᵖ⟨𝓗, ∂ᵖφ⟩`. -/
theorem proposition_4_1 {m : ℕ} (hm : 1 ≤ m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (p : ℕ) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm x},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m x * ((-1 : ℝ) ^ p • smoothDirac^[p]
          (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) x))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x) *
          ((-1 : ℝ) ^ p • smoothDirac^[p] (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) x)))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m ((-1 : ℝ) ^ p • smoothDirac^[p]
          (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) 0) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x) *
          ((-1 : ℝ) ^ p • smoothDirac^[p] (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) x)))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m ((-1 : ℝ) ^ p •
          smoothDirac^[p] (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) 0) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyKernel_diracPow hm hφ hcs p

/-- **[BDeS05, Corollaries 4.1–4.2], p. 6**: `∂ᵖδ = lim_{ε→0+} 𝒫_ε∂ᵖ` and `𝓗∂ᵖ = lim_{ε→0+} 𝒬_ε∂ᵖ`,
on a real test function (`⟨K∂ᵖ, φ⟩ = (−1)ᵖ⟨K, ∂ᵖφ⟩`). -/
theorem corollary_4_1_4_2 {m : ℕ} (hm : 1 ≤ m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (p : ℕ) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm x},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m x * ((-1 : ℝ) ^ p • smoothDirac^[p]
          (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) x))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, (((sphereMeasure (m + 1)).real univ)⁻¹ *
          (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
            euclideanCliffordCoordinateEquiv m ((-1 : ℝ) ^ p • smoothDirac^[p]
              (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) x))
        (𝓝[>] 0) (𝓝 (euclideanCliffordCoordinateEquiv m ((-1 : ℝ) ^ p • smoothDirac^[p]
              (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) 0))) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, (((sphereMeasure (m + 1)).real univ)⁻¹ *
          (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
            euclideanCliffordCoordinateEquiv m ((-1 : ℝ) ^ p • smoothDirac^[p]
              (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) x))
        (𝓝[<] 0) (𝓝 (-euclideanCliffordCoordinateEquiv m ((-1 : ℝ) ^ p • smoothDirac^[p]
              (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) 0))) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m
          ((((sphereMeasure (m + 1)).real univ)⁻¹ *
            (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
              -CliffordAlgebra.ι (euclideanQuadraticForm m) x * ((-1 : ℝ) ^ p • smoothDirac^[p]
                (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) x)))
        (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m
          ((((sphereMeasure (m + 1)).real univ)⁻¹ *
            (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
              -CliffordAlgebra.ι (euclideanQuadraticForm m) x * ((-1 : ℝ) ^ p • smoothDirac^[p]
                (fun y => φ y • (1 : EuclideanCliffordAlgebra m)) x)))
        (𝓝[<] 0) (𝓝 h) :=
  tendsto_poisson_pairing hm (cliffordSmooth_diracPow_smul_one hφ hcs p).1
    (cliffordSmooth_diracPow_smul_one hφ hcs p).2

/-- **[BDeS05, Corollary 4.1], `p = 1`**, p. 6, corrected: `∂δ = lim_{ε→0+}
−((m + 1)/a_{m+1}) 2εx/|ε + x|^{m+3}`, in coordinates on a real test function, `⟨∂δ, φ⟩ⱼ = −∂ⱼφ(0)`
(printed with the opposite sign, `corollary_4_1_printed`). -/
theorem corollary_4_1_one {m : ℕ} (hm : 1 ≤ m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ∫ x, -(((m : ℝ) + 1) / (sphereMeasure (m + 1)).real univ) *
        (2 * ε * x j * (ε ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 3) / 2)) * φ x) (𝓝[>] 0)
      (𝓝 (-coordDeriv j φ 0)) :=
  tendsto_poisson_dirac hm hφ hcs j

/-- **[BDeS05, Corollary 4.2], `p = 1`**, p. 6: `lim_{ε→0+} (2/a_{m+1})(mε² − |x|²)/|ε + x|^{m+3} = 𝓗∂`,
on a real test function, `⟨𝓗∂, φ⟩ = (4π/a_{m+1})⟨T*_{−m−1}, φ⟩` (Proposition 4.2). -/
theorem corollary_4_2_one {m : ℕ} (hm : 1 ≤ m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x, 2 / (sphereMeasure (m + 1)).real univ *
        (((m : ℝ) * ε ^ 2 - euclideanNormSq x) * (ε ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 3) / 2)) *
          φ x) (𝓝[>] 0)
      (𝓝 (4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ)) :=
  tendsto_poisson_hilbertDirac hm hφ hcs

/-- **[BDeS05, §4.2], p. 7**: the Hilbert–Dirac kernel `𝓗∂ = ∂𝓗 = 2πΓ((m + 1)/2)/π^{(m+1)/2}
T*_{−m−1} = (4π/a_{m+1})T*_{−m−1} = −(2/a_{m+1}) Fp 1/r^{m+1}`, the kernel of `(−Δ)^{1/2}`:
`⟨𝓗∂, φ⟩ = ∑ⱼ⟨𝓗, ∂ⱼφ⟩ⱼ`. -/
theorem section_4_2_hilbert_dirac {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    (∑ j, 2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ))
        (coordDeriv j φ)) =
        2 * π * (Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
          normalizedRadialT m (-(m : ℝ) - 1) φ ∧
      2 * π * (Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
          normalizedRadialT m (-(m : ℝ) - 1) φ =
        4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ ∧
      4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ =
        -(2 / (sphereMeasure (m + 1)).real univ) * radialFinitePart m (-(m : ℝ) - 1) φ :=
  hilbertDirac_kernel hφ hcs

/-- **[BDeS05, Proposition 4.2], p. 7**, `p = 2k + 1`: `𝓗∂^{2k+1} = ∂^{2k+1}𝓗 =
(4π/a_{m+1})T*_{−m−1}∂^{2k} = 2(2π)^{k+1}/a_{m+1} (m + 1)(m + 3)⋯(m + 2k − 1) T*_{−m−2k−1}`. -/
theorem proposition_4_2_odd {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ℕ) :
    (-1) ^ k * ∑ j, 2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (coordDeriv j (hessianTrace^[k] φ)) =
      2 * (2 * π) ^ (k + 1) / (sphereMeasure (m + 1)).real univ *
        (∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
          normalizedRadialT m (-(m : ℝ) - 2 * k - 1) φ :=
  hilbertDirac_odd hm hφ hcs k

/-- **[BDeS05, Proposition 4.2], p. 7**, `p = 2k`: `𝓗∂^{2k} = ∂^{2k}𝓗 = 𝓗(−Δ)ᵏ =
−(2/a_{m+1})U*_{−m}∂^{2k} = −2(2π)ᵏ/a_{m+1} (m + 1)(m + 3)⋯(m + 2k − 1) U*_{−m−2k}`. -/
theorem proposition_4_2_even {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) (k : ℕ) :
    (-1) ^ k * (2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (hessianTrace^[k] φ)) =
      -(2 * (2 * π) ^ k / (sphereMeasure (m + 1)).real univ *
        (∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
          normalizedRadialUCoord m j (-(m : ℝ) - 2 * k) φ) :=
  hilbertDirac_even hm hφ hcs j k

/-- **[BDeS05, §4.2], p. 7**, `E^{(2k)}(0±)`: the term `±½∂^{2k}δ` is
`±2^{2k−1}Γ(m/2 + k)/π^{m/2−k} T*_{−m−2k}`. -/
theorem section_4_2_even_delta {m : ℕ} (hm : 0 < m) (k : ℕ) (φ : EuclideanPoint m → ℝ) :
    1 / 2 * ((-1) ^ k * (hessianTrace^[k] φ) 0) =
      2 ^ (2 * k) / 2 * Gamma ((m : ℝ) / 2 + k) / π ^ ((m : ℝ) / 2 - k) *
        normalizedRadialT m (-(m : ℝ) - 2 * k) φ :=
  half_diracPow_even_delta hm k φ

/-- **[BDeS05, §4.2], p. 7**, `E^{(2k)}(0±)`: the term `½𝓗∂^{2k}` is
`−2^{2k−1}Γ((m + 1)/2 + k)/π^{(m+1)/2−k} U*_{−m−2k}`. -/
theorem section_4_2_even_hilbert {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) (k : ℕ) :
    1 / 2 * ((-1) ^ k * (2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (hessianTrace^[k] φ))) =
      -(2 ^ (2 * k) / 2 * Gamma (((m : ℝ) + 1) / 2 + k) / π ^ (((m : ℝ) + 1) / 2 - k) *
        normalizedRadialUCoord m j (-(m : ℝ) - 2 * k) φ) :=
  half_hilbertDirac_even hm hφ hcs j k

/-- **[BDeS05, §4.2], p. 7**, `E^{(2k+1)}(0±)`: the term `±½∂^{2k+1}δ` is
`∓2^{2k}Γ(m/2 + k + 1)/π^{m/2−k} U*_{−m−2k−1}`. -/
theorem section_4_2_odd_delta {m : ℕ} (hm : 0 < m) (j : Fin m) (k : ℕ)
    (φ : EuclideanPoint m → ℝ) :
    1 / 2 * (-(-1) ^ k * coordDeriv j (hessianTrace^[k] φ) 0) =
      -(2 ^ (2 * k) * Gamma ((m : ℝ) / 2 + k + 1) / π ^ ((m : ℝ) / 2 - k) *
        normalizedRadialUCoord m j (-(m : ℝ) - 2 * k - 1) φ) :=
  half_diracPow_odd_delta hm j k φ

/-- **[BDeS05, §4.2], p. 7**, `E^{(2k+1)}(0±)`: the term `½𝓗∂^{2k+1}` is
`2^{2k}Γ((m + 1)/2 + k)/π^{(m−1)/2−k} T*_{−m−2k−1}`. -/
theorem section_4_2_odd_hilbert {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ℕ) :
    1 / 2 * ((-1) ^ k * ∑ j, 2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (coordDeriv j (hessianTrace^[k] φ))) =
      2 ^ (2 * k) * Gamma (((m : ℝ) + 1) / 2 + k) / π ^ (((m : ℝ) - 1) / 2 - k) *
        normalizedRadialT m (-(m : ℝ) - 2 * k - 1) φ :=
  half_hilbertDirac_odd hm hφ hcs k

/-- **[BDeS05, §4.2], p. 8**, `𝓕[E^{(2k)}(0±)] = ±(1 ± iξ)/2 (2πρ)^{2k}`: the part `±½∂^{2k}δ`,
`⟨∂^{2k}δ, 𝓕φ⟩ = ⟨(2πρ)^{2k}, φ⟩`. -/
theorem section_4_2_fourier_even_delta {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : ℕ)
    (φ : 𝓢(V, ℂ)) :
    (-1) ^ k * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[k] (𝓕 φ)) 0 =
      ∫ y, ((2 * π) ^ (2 * k) * ‖y‖ ^ (2 * k) : ℂ) * φ y :=
  neg_one_pow_mul_iterate_laplacian_fourier_apply_zero k φ

/-- **[BDeS05, §4.2], p. 8**, `𝓕[E^{(2k)}(0±)]`: the part `½𝓗∂^{2k}`,
`⟨𝓗∂^{2k}, 𝓕φ⟩ = ⟨iω(2πρ)^{2k}, φ⟩`, in the direction `v`. -/
theorem section_4_2_fourier_even_hilbert {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (v : V) (k : ℕ) (φ : 𝓢(V, ℂ)) :
    ((-(Real.Gamma ((Module.finrank ℝ V + 1) / 2) /
        π ^ (((Module.finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        uStar V v (-(Module.finrank ℝ V : ℂ)) ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] (𝓕 φ)) =
      Complex.I * ∫ ξ, ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ) * φ ξ :=
  hilbertKernel_neg_laplacian_iterate_fourier v k φ

/-- **[BDeS05, §4.2], p. 8**, `𝓕[E^{(2k+1)}(0±)] = (1 ± iξ)/2 (2πρ)^{2k+1}`: the part `±½∂^{2k+1}δ`,
`⟨∂^{2k+1}δ, 𝓕φ⟩ = ⟨iω(2πρ)^{2k+1}, φ⟩`, in the direction `e`. -/
theorem section_4_2_fourier_odd_delta {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : ℕ)
    (φ : 𝓢(V, ℂ)) (e : V) :
    -(∂_{e} ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] (𝓕 φ))) 0 =
      Complex.I * ∫ ξ, ((⟪ξ, e⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * k + 1) : ℝ) : ℂ) * φ ξ :=
  neg_lineDerivOp_neg_laplacian_iterate_fourier_apply_zero k φ e

/-- **[BDeS05, §4.2], p. 8**, `𝓕[E^{(2k+1)}(0±)]`: the part `½𝓗∂^{2k+1}`,
`⟨𝓗∂^{2k+1}, 𝓕φ⟩ = ⟨(2πρ)^{2k+1}, φ⟩`. -/
theorem section_4_2_fourier_odd_hilbert {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (k : ℕ) (φ : 𝓢(V, ℂ)) :
    ((2 * π * Real.Gamma ((Module.finrank ℝ V + 1) / 2) /
        π ^ (((Module.finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) *
        tStar V (-(Module.finrank ℝ V : ℂ) - 1) ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] (𝓕 φ)) =
      ∫ ξ, (((2 * π * ‖ξ‖) ^ (2 * k + 1) : ℝ) : ℂ) * φ ξ :=
  hilbertDirac_neg_laplacian_iterate_fourier k φ

/-- **[BDeS05, §4.2], p. 8**: the Clifford–Heaviside functions `ψ^± = ½(1 ± iω)` satisfy
`ψ⁺ + ψ⁻ = 1`, `ψ⁺ψ⁻ = ψ⁻ψ⁺ = 0`, `(ψ^±)² = ψ^±`. -/
theorem section_4_2_heaviside {m : ℕ} {x : EuclideanPoint m} (hx : x ≠ 0) :
    cliffordHeavisidePos x + cliffordHeavisideNeg x = 1 ∧
      cliffordHeavisidePos x * cliffordHeavisideNeg x = 0 ∧
      cliffordHeavisideNeg x * cliffordHeavisidePos x = 0 ∧
      cliffordHeavisidePos x * cliffordHeavisidePos x = cliffordHeavisidePos x ∧
      cliffordHeavisideNeg x * cliffordHeavisideNeg x = cliffordHeavisideNeg x :=
  cliffordHeaviside_relations hx

/-- **[BDeS05, Proposition 4.3], pp. 8–9**, for a Clifford-valued test function `f`: the boundary
values of `C^{(p)}[f] = E^{(p)} ∗ f = C[∂ᵖf]` are `C^{(p)±}[f] = C^±[∂ᵖf] = ±½∂ᵖf + ½H[∂ᵖf]`,
`H[∂ᵖf] = 𝓗∂ᵖ ∗ f` the principal value. -/
theorem proposition_4_3 {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (p : ℕ)
    (x : EuclideanPoint m) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * smoothDirac^[p] f (x - u)))
        (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m
          (cauchyKernelE m (x₀, x - y) * smoothDirac^[p] f y))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (smoothDirac^[p] f x) +
          (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m
          (cauchyKernelE m (x₀, x - y) * smoothDirac^[p] f y))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (smoothDirac^[p] f x) +
          (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyTransform_plemelj hm (cliffordSmooth_smoothDirac_iterate hf p)
    (hasCompactSupport_smoothDirac_iterate hfc p) x

/-! ### §5: the Fourier symbols -/

/-- **[BDeS05, §5], p. 10**: `𝓕[(−Δ)δ ∗ f] = 4π²r²𝓕[f]` (printed `4πr²`, `section_5_laplace_printed`). -/
theorem section_5_laplace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 (-(Δ f)) y = ((4 * π ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ) * 𝓕 f y :=
  fourier_neg_laplacian f y

/-- **[BDeS05, §5], p. 10**: `𝓕[∂δ ∗ f] = 2πix𝓕[f]`, in a coordinate: `𝓕[∂_e f] = 2πi⟨y, e⟩𝓕[f]`. -/
theorem section_5_dirac {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (φ : 𝓢(V, ℂ)) (e x : V) :
    𝓕 (∂_{e} φ) x = (2 * π * Complex.I * ⟪x, e⟫_ℝ) * 𝓕 φ x :=
  fourier_lineDerivOp_apply φ e x

/-- **[BDeS05, §5], p. 10, and Table 1**: `𝓕[H[f]] = 𝓕[𝓗 ∗ f] = iω𝓕[f]`,
`𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`, in the direction `v`. -/
theorem section_5_hilbert {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((-(Real.Gamma ((Module.finrank ℝ V + 1) / 2) /
      π ^ (((Module.finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) •
        uStar V v (-(Module.finrank ℝ V : ℂ))) f y =
      𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_uStar_neg_finrank v f y

/-- **[BDeS05, §5], p. 10**: `H² = 1` and `𝓗 ∗ 𝓗 = δ`, on the symbol: `(iω)² = 1`, `ω = x/|x|`. -/
theorem section_5_hilbert_sq {m : ℕ} {x : EuclideanPoint m} (hx : x ≠ 0) :
    iVec (unitDirection x) * iVec (unitDirection x) = 1 :=
  iVec_unitDirection_mul_self hx

/-- **[BDeS05, §5], p. 10, and Table 1**: `𝓕[𝓗∂ ∗ f] = 2πr𝓕[f]`, `r = |ix|`,
`𝓗∂ = 2πΓ((m + 1)/2)/π^{(m+1)/2} T*_{−m−1}` (printed `2√πr`, `section_5_hilbert_dirac_printed`). -/
theorem section_5_hilbert_dirac {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (f : 𝓢(V, ℂ))
    (y : V) :
    temperedConvolve ((((2 * π * Real.Gamma ((Module.finrank ℝ V + 1) / 2) /
      π ^ (((Module.finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) •
        tStar V (-(Module.finrank ℝ V : ℂ) - 1)) f y =
      𝓕⁻ (fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_tStar_neg_finrank_sub_one f y

/-- **[BDeS05, Table 1], rows 2 and 4**, p. 11: `∂^{2k} = (2π)^{2k}Γ(m/2 + k)/π^{m/2+k} T*_{−m−2k}∗`
(row 2: `k = 1`, `−Δ = ∂²`): `⟨∂^{2k}δ, φ⟩ = (−1)ᵏΔᵏφ(0)`. -/
theorem table_1_even {m : ℕ} (hm : 0 < m) (k : ℕ) (φ : EuclideanPoint m → ℝ) :
    (-1) ^ k * (hessianTrace^[k] φ) 0 =
      (2 * π) ^ (2 * k) * Gamma ((m : ℝ) / 2 + k) / π ^ ((m : ℝ) / 2 + k) *
        normalizedRadialT m (-(m : ℝ) - 2 * k) φ :=
  diracPow_even_delta hm k φ

/-- **[BDeS05, Table 1], rows 1 and 3**, p. 11: `∂^{2k+1} = −(2π)^{2k+1}Γ(m/2 + k + 1)/π^{m/2+k+1}
U*_{−m−2k−1}∗` (row 1: `k = 0`): `⟨∂^{2k+1}δ, φ⟩ⱼ = −(−1)ᵏ∂ⱼΔᵏφ(0)`. -/
theorem table_1_odd {m : ℕ} (hm : 0 < m) (j : Fin m) (k : ℕ) (φ : EuclideanPoint m → ℝ) :
    -(-1) ^ k * coordDeriv j (hessianTrace^[k] φ) 0 =
      -((2 * π) ^ (2 * k + 1) * Gamma ((m : ℝ) / 2 + k + 1) / π ^ ((m : ℝ) / 2 + k + 1)) *
        normalizedRadialUCoord m j (-(m : ℝ) - 2 * k - 1) φ :=
  diracPow_odd_delta hm j k φ

/-- **[BDeS05, Table 1], row 3**, p. 11, the Fourier side: `𝓕[∂^{2k+1}] = 2πix(2πr)^{2k}`, in a
coordinate: `𝓕[∂_e(−Δ)ᵏf] = 2πi⟨y, e⟩(2πr)^{2k}𝓕[f]`. -/
theorem table_1_row_3_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : ℕ) (f : 𝓢(V, ℂ)) (e y : V) :
    𝓕 (∂_{e} ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f)) y =
      (2 * π * Complex.I * ⟪y, e⟫_ℝ) * ((((2 * π * ‖y‖) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f y) :=
  fourier_lineDerivOp_neg_laplacian_iterate k f e y

/-- **[BDeS05, Table 1], row 4**, p. 11, the Fourier side: `𝓕[∂^{2k}] = (2πr)^{2k}`,
`∂^{2k} = (−Δ)ᵏ`. -/
theorem table_1_row_4_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y = (((2 * π * ‖y‖) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f y :=
  fourier_neg_laplacian_iterate k f y

/-- **[BDeS05, Table 1], row 7**, p. 11, the Fourier side: `𝓕[𝓗∂^{2k+1}] = (2πr)^{2k+1}`,
`𝓗∂^{2k+1} ∗ f = 𝓗∂ ∗ (−Δ)ᵏf`. -/
theorem table_1_row_7_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (k : ℕ)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((2 * π * Real.Gamma ((Module.finrank ℝ V + 1) / 2) /
      π ^ (((Module.finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) •
        tStar V (-(Module.finrank ℝ V : ℂ) - 1)) ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
      𝓕⁻ (fun ξ => (((2 * π * ‖ξ‖) ^ (2 * k + 1) : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_hilbertDirac_neg_laplacian_iterate k f y

/-- **[BDeS05, Table 1], row 8**, p. 11, the Fourier side: `𝓕[𝓗∂^{2k}] = iω(2πr)^{2k}`,
`𝓗∂^{2k} ∗ f = 𝓗 ∗ (−Δ)ᵏf`, in the direction `v`. -/
theorem table_1_row_8_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (k : ℕ)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((-(Real.Gamma ((Module.finrank ℝ V + 1) / 2) /
      π ^ (((Module.finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) •
        uStar V v (-(Module.finrank ℝ V : ℂ))) ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
      𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_hilbertKernel_neg_laplacian_iterate v k f y

/-! ### §4.3 and Table 1, rows 9–11: complex powers, from [5] = [BDKDE04]

The convolutions of `T*`, `U*` are those of [5] (`Literature/BrackxEtAl2004ComplexDiracPowers.lean`),
genuine on the Fourier side (`ClassicalAnalysis/DistributionTheory/TemperedProduct.lean`) for `Re μ > −m`; Clifford-valued
kernels in components; `∂^μ = z⁺_μ a_μ T*_{−m−μ} ∗ − z⁻_μ b_μ U*_{−m−μ} ∗` with scalar part
`diracPowScalar` and vector part `diracPowVector`; `E^{(μ)}(0±)` is read through its stated kernels,
`±½∂^μδ + ½𝓗∂^μ`. -/

/-- **[BDeS05, §4.3], p. 9**: `T*_{−m−μ} ∗ U*_{−m} = U*_{−m} ∗ T*_{−m−μ} =
π^{m/2}Γ((m + μ + 1)/2)/(Γ((m + 1)/2)Γ((m + μ)/2)) U*_{−m−μ}`, in the direction `v`, a genuine
convolution for `Re μ > −m`. -/
theorem section_4_3_tu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {μ : ℂ} (v : V)
    (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolution (uStar V v (-Module.finrank ℝ V)) (tStar V (-Module.finrank ℝ V - μ))
      (((π : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) * Complex.Gamma ((Module.finrank ℝ V + μ + 1) / 2) *
        (Complex.Gamma ((Module.finrank ℝ V + 1) / 2))⁻¹ *
          (Complex.Gamma ((Module.finrank ℝ V + μ) / 2))⁻¹) •
            uStar V v (-Module.finrank ℝ V - μ)) :=
  isTemperedConvolution_uStar_neg_finrank_tStar v hμ

/-- **[BDeS05, §4.3], p. 9**: `U*_{−m} ∗ U*_{−m−μ} = U*_{−m−μ} ∗ U*_{−m} =
π^{m/2+1}Γ((m + μ)/2)/(Γ((m + 1)/2)Γ((m + μ + 1)/2)) T*_{−m−μ}`, the scalar part
`−∑ᵢ U*_{−m,bᵢ} ∗ U*_{−m−μ,bᵢ}`, a genuine convolution for `Re μ > −m`. -/
theorem section_4_3_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) {μ : ℂ} (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) (-Module.finrank ℝ V))
      (fun i => uStar V (b i) (-Module.finrank ℝ V - μ))
      ((-((π : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2 + 1) *
        Complex.Gamma ((Module.finrank ℝ V + μ) / 2) *
          (Complex.Gamma ((Module.finrank ℝ V + 1) / 2))⁻¹ *
            (Complex.Gamma ((Module.finrank ℝ V + μ + 1) / 2))⁻¹)) •
              tStar V (-Module.finrank ℝ V - μ)) :=
  isTemperedConvolutionSum_uStar_neg_finrank_uStar b hμ

/-- **[BDeS05, §4.3], p. 9, and Table 1, row 11, p. 11**: `∂^μ𝓗 = 𝓗∂^μ =
z⁻_μ a_μ T*_{−m−μ} − z⁺_μ b_μ U*_{−m−μ}`, the scalar part: `−∑ᵢ 𝓗_{bᵢ} ∗ (∂^μ)_{bᵢ} =
z⁻_μ a_μ T*_{−m−μ}`, a genuine convolution for `Re μ > −m`. -/
theorem section_4_3_hilbert_dirac_pow_scalar {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {μ : ℂ}
    (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i))
      (fun i => diracPowVector V (b i) μ)
      ((-(zMinus μ * powConstA V μ)) • tStar V (-Module.finrank ℝ V - μ)) :=
  isTemperedConvolutionSum_hilbertKernelStar_diracPowVector b hμ

/-- **[BDeS05, §4.3], p. 9, and Table 1, row 11, p. 11**: the vector part of `𝓗∂^μ`,
`𝓗_v ∗ (z⁺_μ a_μ T*_{−m−μ}) = −z⁺_μ b_μ ⟨U*_{−m−μ}⟩_v`, genuine for `Re μ > −m`. -/
theorem section_4_3_hilbert_dirac_pow_vector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (v : V) {μ : ℂ} (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolution (hilbertKernelStar V v) (diracPowScalar V μ)
      ((-(zPlus μ * powConstB V μ)) • uStar V v (-Module.finrank ℝ V - μ)) :=
  isTemperedConvolution_hilbertKernelStar_diracPowScalar v hμ

/-- **[BDeS05, §4.3], p. 9**: `E^{(μ)}(0+) = ½∂^μδ + ½𝓗∂^μ =
2^{μ−1}Γ((m + μ)/2)/π^{(m−μ)/2} T*_{−m−μ} − 2^{μ−1}Γ((m + μ + 1)/2)/π^{(m−μ+1)/2} U*_{−m−μ}`, the
coefficients of `T*_{−m−μ}` and `U*_{−m−μ}`. -/
theorem section_4_3_cauchy_plus {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : ℂ) :
    (zPlus μ * powConstA V μ + zMinus μ * powConstA V μ) / 2 =
        (2 : ℂ) ^ (μ - 1) * Complex.Gamma ((Module.finrank ℝ V + μ) / 2) *
          ((π : ℂ) ^ ((Module.finrank ℝ V - μ) / 2))⁻¹ ∧
      (-(zMinus μ * powConstB V μ) + -(zPlus μ * powConstB V μ)) / 2 =
        -((2 : ℂ) ^ (μ - 1) * Complex.Gamma ((Module.finrank ℝ V + μ + 1) / 2) *
          ((π : ℂ) ^ ((Module.finrank ℝ V - μ + 1) / 2))⁻¹) :=
  cauchyPow_plus_coeffs μ

/-- **[BDeS05, §4.3], p. 9**: `E^{(μ)}(0−) = −½∂^μδ + ½𝓗∂^μ =
−e^{iπμ}(2^{μ−1}Γ((m + μ)/2)/π^{(m−μ)/2} T*_{−m−μ} + 2^{μ−1}Γ((m + μ + 1)/2)/π^{(m−μ+1)/2}
U*_{−m−μ})`, the coefficients. -/
theorem section_4_3_cauchy_minus {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : ℂ) :
    (-(zPlus μ * powConstA V μ) + zMinus μ * powConstA V μ) / 2 =
        -Complex.exp (Complex.I * π * μ) * ((2 : ℂ) ^ (μ - 1) *
          Complex.Gamma ((Module.finrank ℝ V + μ) / 2) *
            ((π : ℂ) ^ ((Module.finrank ℝ V - μ) / 2))⁻¹) ∧
      (zMinus μ * powConstB V μ + -(zPlus μ * powConstB V μ)) / 2 =
        -Complex.exp (Complex.I * π * μ) * ((2 : ℂ) ^ (μ - 1) *
          Complex.Gamma ((Module.finrank ℝ V + μ + 1) / 2) *
            ((π : ℂ) ^ ((Module.finrank ℝ V - μ + 1) / 2))⁻¹) :=
  cauchyPow_minus_coeffs μ

/-- **[BDeS05, §4.3], p. 9**: `F[E^{(μ)}(0±)] = ±(e^{iπμ})(2π)^μ T_μ (1 ± iω)/2`: the scalar part
`c a_μ T*_{−m−μ}` (`c = ½`, resp. `−½e^{iπμ}`) has the symbol `c(2π|ξ|)^μ`, `Re μ > −m`. -/
theorem section_4_3_cauchy_fourier_scalar {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (c : ℂ) {μ : ℂ} (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsFunctionDist (𝓕 ((c * powConstA V μ) • tStar V (-Module.finrank ℝ V - μ)))
      (fun ξ => c * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ) :=
  isFunctionDist_fourier_powConstA_tStar c hμ

/-- **[BDeS05, §4.3], p. 9**: the vector part `c b_μ U*_{−m−μ}` (`c = −½`, resp. `−½e^{iπμ}`) of
`E^{(μ)}(0±)` has the symbol `−ic(2π|ξ|)^μ ⟨ω, v⟩`, `Re μ > −m`. -/
theorem section_4_3_cauchy_fourier_vector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (v : V) (c : ℂ) {μ : ℂ} (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsFunctionDist (𝓕 ((c * powConstB V μ) • uStar V v (-Module.finrank ℝ V - μ)))
      (fun ξ => -Complex.I * c * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)) :=
  isFunctionDist_fourier_powConstB_uStar v c hμ

/-- **[BDeS05, Table 1, row 9], p. 11**: `∂^μ = z⁺_μ a_μ T*_{−m−μ} ∗ − z⁻_μ b_μ U*_{−m−μ} ∗` with the
symbol `(i x)^μ = z⁺_μ T_μ + iz⁻_μ U_μ`, i.e. `(2π|ξ|)^μ(z⁺_μ + iz⁻_μ ω)`: the scalar part,
`Re μ > −m`. -/
theorem table_1_row_9_scalar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {μ : ℂ}
    (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowScalar V μ) f y =
      𝓕⁻ (fun ξ => zPlus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ * 𝓕 f ξ) y :=
  temperedConvolve_diracPowScalar hμ f y

/-- **[BDeS05, Table 1, row 9], p. 11**: the vector part of `∂^μ`, symbol `iz⁻_μ(2π|ξ|)^μ ⟨ω, v⟩`. -/
theorem table_1_row_9_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) {μ : ℂ}
    (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowVector V v μ) f y =
      𝓕⁻ (fun ξ => Complex.I * zMinus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ *
        ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_diracPowVector v hμ f y

/-- **[BDeS05, Table 1, row 10], p. 11**: `(−Δ)^μ = c_μ T*_{−m−2μ} ∗`,
`c_μ = 2^{2μ}Γ(m/2 + μ)/π^{m/2−μ}`, with the symbol `r^{2μ}`, i.e. `(2π|ξ|)^{2μ}`, `Re 2μ > −m`. -/
theorem table_1_row_10 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {μ : ℂ}
    (hμ : -(Module.finrank ℝ V : ℝ) < (2 * μ).re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (powConstA V (2 * μ) • tStar V (-Module.finrank ℝ V - 2 * μ)) f y =
      𝓕⁻ (fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ (2 * μ) * 𝓕 f ξ) y :=
  temperedConvolve_negLaplacianPow hμ f y

/-- **[BDeS05, Table 1, row 11], p. 11**: `𝓗∂^μ = z⁻_μ a_μ T*_{−m−μ} ∗ − z⁺_μ b_μ U*_{−m−μ} ∗` with
the symbol `iω(ix)^μ = z⁻_μ T_μ + iz⁺_μ U_μ`: the scalar part has the symbol `z⁻_μ(2π|ξ|)^μ`. -/
theorem table_1_row_11_scalar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {μ : ℂ}
    (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsFunctionDist (𝓕 ((zMinus μ * powConstA V μ) • tStar V (-Module.finrank ℝ V - μ)))
      (fun ξ => zMinus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ) :=
  isFunctionDist_fourier_powConstA_tStar (zMinus μ) hμ

/-- **[BDeS05, Table 1, row 11], p. 11**: the vector part `−z⁺_μ b_μ U*_{−m−μ}` of `𝓗∂^μ` has the
symbol `iz⁺_μ(2π|ξ|)^μ ⟨ω, v⟩`. -/
theorem table_1_row_11_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) {μ : ℂ}
    (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsFunctionDist (𝓕 ((-zPlus μ * powConstB V μ) • uStar V v (-Module.finrank ℝ V - μ)))
      (fun ξ => -Complex.I * -zPlus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ *
        ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)) :=
  isFunctionDist_fourier_powConstB_uStar v (-zPlus μ) hμ

/-! ### §6: historical comment -/

/-- **[BDeS05, §6], p. 11**: Riesz's normalization
`R_α = Γ((m − α)/2)/(2^απ^{m/2}Γ(α/2)) Fp r^{α−m} = Γ((m − α)/2)/(2^απ^{(α+m)/2}) T*_{α−m}`,
`α ≠ −2l`, on a real test function (`rieszStar` of [BDeS04b]). -/
theorem section_6_riesz {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {α : ℝ} (hα : ∀ l : ℕ, α ≠ -(2 * l : ℝ)) :
    rieszStar (V := EuclideanSpace ℝ (Fin m)) α (testSchwartz hφ hcs) =
      ((Real.Gamma ((m - α) / 2) / (2 ^ α * π ^ ((m : ℝ) / 2) * Real.Gamma (α / 2)) : ℝ) :
        ℂ) * (radialFinitePart m (α - m) φ : ℂ) :=
  rieszStar_testSchwartz hm hφ hcs hα

/-- **[BDeS05, §6], p. 11**: `R_{−2l} = (−Δ)ˡδ = 2^{2l}Γ(m/2 + l)/π^{m/2−l} T*_{−m−2l}`. -/
theorem section_6_riesz_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (l : ℕ)
    (φ : 𝓢(V, ℂ)) :
    rieszStar (V := V) (-(2 * l : ℝ)) φ = (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0 :=
  rieszStar_neg_two_mul l φ

/-- **[BDeS05, §6], p. 12**: `𝓕[R_α] = (2πρ)^{−α}`, `α < m`, in the paper's Fourier transform (the
printed `(2π)^{−m}ρ^{−α}` is Riesz's, for his transform `(2π)^{−m}∫ f(x)e^{−i⟨x, y⟩} dx`). -/
theorem section_6_riesz_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {α : ℝ}
    (hα : α < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    𝓕 (rieszStar (V := V) α) φ = ∫ ξ, (((2 * π * ‖ξ‖) ^ (-α) : ℝ) : ℂ) * φ ξ :=
  fourier_rieszStar hα φ

/-- **[BDeS05, §6], p. 12**: `𝓕[R_α] = (2π)^{−m}ρ^{−α}` as printed, `α < m`, with `𝓕` read as Riesz's
transform `F′[f](y) = (2π)^{−m}∫ f(x)e^{−i⟨x, y⟩} dx` (`rieszFourierSchwartz` of [BDeS04b]):
`⟨R_α, F′φ⟩ = (2π)^{−m}∫ |ξ|^{−α}φ(ξ) dξ`. -/
theorem section_6_riesz_fourier_riesz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {α : ℝ}
    (hα : α < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    rieszStar (V := V) α (rieszFourierSchwartz V φ) =
      (((2 * π) ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) * ∫ ξ, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * φ ξ :=
  rieszStar_rieszFourierSchwartz hα φ

/-- **[BDeS05, §6], p. 12**: Horváth's kernels `N⃗_α = −∇⃗R_{α+1} ≈
Γ((m − α + 1)/2)/(2^απ^{(α+m+1)/2}) U*_{α−m}`, in each direction, `α ≠ m − 1`. -/
theorem section_6_horvath {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {α : ℝ}
    (hα : α ≠ Module.finrank ℝ V - 1) (v : V) :
    -∂_{v} (rieszStar (V := V) (α + 1)) =
      ((Real.Gamma ((Module.finrank ℝ V - α + 1) / 2) /
        (2 ^ α * π ^ ((α + Module.finrank ℝ V + 1) / 2)) : ℝ) : ℂ) •
          uStar V v ((α : ℂ) - Module.finrank ℝ V) :=
  neg_lineDerivOp_rieszStar hα v

/-- **[BDeS05, §6], pp. 12–13**: `N⃗_1 ≈ (1/a_m) ω/r^{m−1} = Γ(m/2)/(2π^{m/2+1}) U*_{1−m}`, in the
direction `v`. -/
theorem section_6_horvath_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (φ : 𝓢(V, ℂ)) :
    ((Real.Gamma (Module.finrank ℝ V / 2) / (2 * π ^ ((Module.finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) *
      uStar V v (1 - Module.finrank ℝ V) φ =
      ∫ x, ((Real.Gamma (Module.finrank ℝ V / 2) / (2 * π ^ ((Module.finrank ℝ V : ℝ) / 2)) *
        (⟪x, v⟫_ℝ / ‖x‖ ^ Module.finrank ℝ V) : ℝ) : ℂ) * φ x :=
  uStar_one_sub_finrank_apply v φ

/-- **[BDeS05, §6], p. 13**: `∂(−Γ(m/2)/(2π^{m/2+1}) U*_{1−m}) = δ` (Lemma 3.1 (ii)), its scalar
part. -/
theorem section_6_horvath_one_dirac {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ((Real.Gamma (Module.finrank ℝ V / 2) / (2 * π ^ ((Module.finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) •
      ∑ i, ∂_{b i} (uStar V (b i) (1 - Module.finrank ℝ V)) = TemperedDistribution.delta (0 : V) :=
  sum_lineDerivOp_uStar_one_sub_finrank b

/-- **[BDeS05, §6], p. 13**: `N⃗_0 = Γ((m + 1)/2)/π^{(m+1)/2} x⃗/r^{m+1} = (2/a_{m+1}) x⃗/r^{m+1}`. -/
theorem section_6_horvath_zero (m : ℕ) :
    Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2) = 2 / (sphereMeasure (m + 1)).real univ :=
  horvathKernel_zero_const m

/-- **[BDeS05, §6], p. 13**: `Λ = ∇⃗∘N⃗_0 = −∇⃗∘(∇⃗R_1) = (−Δ)R_1 = R_{−1}` and `Λ = 𝓗∂ = ∂𝓗 =
(4π/a_{m+1})T*_{−m−1}`, `m ≥ 2`. -/
theorem section_6_lambda {m : ℕ} (hm : 2 ≤ m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    -(Gamma (((m : ℝ) - 1) / 2) / (2 * π ^ (((m : ℝ) + 1) / 2)) *
        normalizedRadialT m (1 - m) (hessianTrace φ)) =
      2 * Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) - 1) / 2) *
        normalizedRadialT m (-(m : ℝ) - 1) φ ∧
    -∑ j, Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2) *
        normalizedRadialUCoord m j (-(m : ℝ)) (coordDeriv j φ) =
      2 * Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) - 1) / 2) *
        normalizedRadialT m (-(m : ℝ) - 1) φ ∧
    2 * Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) - 1) / 2) *
        normalizedRadialT m (-(m : ℝ) - 1) φ =
      4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ :=
  lambda_kernel hm hφ hcs

/-! ### Errata: the printed forms that fail -/

/-- **[BDeS05, Corollary 4.1], `p = 1`**, p. 6, as printed: `∂δ = lim_{ε→0+} ((m + 1)/a_{m+1})
2εx/|ε + x|^{m+3}` fails: the right side is `−∂δ`; for `φ(x) = x₁b(x)`, `b` a bump equal to `1` near
`0`, the printed integrals tend to `∂₁φ(0) = 1`, not to `⟨∂δ, φ⟩₁ = −1`. -/
theorem corollary_4_1_printed {m : ℕ} (hm : 1 ≤ m) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∃ j : Fin m,
      ¬Tendsto (fun ε : ℝ => ∫ x, (((m : ℝ) + 1) / (sphereMeasure (m + 1)).real univ) *
        (2 * ε * x j * (ε ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 3) / 2)) * φ x) (𝓝[>] 0)
        (𝓝 (-coordDeriv j φ 0)) :=
  exists_not_tendsto_poisson_dirac_printed hm

/-- **[BDeS05, §5], p. 10**, as printed: `𝓕[(−Δ)δ ∗ f] = 4πr²𝓕[f]` fails; the symbol is `4π²r²`. -/
theorem section_5_laplace_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    ¬ ∀ (f : 𝓢(V, ℂ)) (y : V), 𝓕 (-(Δ f)) y = ((4 * π * ‖y‖ ^ 2 : ℝ) : ℂ) * 𝓕 f y :=
  not_forall_fourier_neg_laplacian_printed

/-- **[BDeS05, §5], p. 10**, as printed: `𝓕[𝓗∂ ∗ f] = 2√πr𝓕[f]` fails; the symbol is `2πr`. -/
theorem section_5_hilbert_dirac_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    ¬ ∀ (f : 𝓢(V, ℂ)) (y : V),
      temperedConvolve ((((2 * π * Real.Gamma ((Module.finrank ℝ V + 1) / 2) /
        π ^ (((Module.finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) •
          tStar V (-(Module.finrank ℝ V : ℂ) - 1)) f y =
        𝓕⁻ (fun ξ => ((2 * Real.sqrt π * ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  not_forall_temperedConvolve_hilbertDirac_printed

end CliffordAnalysis.BDeS05
