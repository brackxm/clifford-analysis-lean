/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.FourierMultiplierL2
public import ClassicalAnalysis.PotentialTheory.LogFundamental
public import CliffordAnalysis.Hardy.DiracEigenHardyModes
public import CliffordAnalysis.Hardy.GeneralizedCauchyBoundary
public import CliffordAnalysis.Hardy.HalfSpaceConjugateHarmonic
public import CliffordAnalysis.Hardy.HilbertTransformDilation
public import CliffordAnalysis.Hardy.SphereConjugateHarmonic
public import CliffordAnalysis.Hardy.SpherePlemelj
public import CliffordAnalysis.Harmonic.MonogenicModule
public import CliffordAnalysis.Spherical.GeneralizedHilbertKernels
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic
public import CliffordAnalysis.Spherical.SurfaceFischer
public import CliffordAnalysis.Transform.HyperplaneRadonHilbert
public import CliffordAnalysis.Spherical.RadonSphericalHarmonic

/-!
# [BDKD07]: On generalized Hilbert transforms and their interaction with the Radon transform

F. Brackx, B. De Knock and H. De Schepper, "On generalized Hilbert transforms and their interaction
with the Radon transform in Clifford analysis," *Mathematical Methods in the Applied Sciences*
30(9), 2007, 1071–1092, doi:10.1002/mma.826 (the volume, issue and pages from a citation of the
paper; no zbMATH record was found).  Read in the authors' preprint (18 pp., numbered 1–18) and its
LaTeX source; the preprint's pages are cited.  §1, pp. 1–2: introduction (the line and Riesz
transforms, Horváth's `𝓗 = ∑ e_jR_j`).  §2, pp. 3–4: Clifford analysis.  §3, pp. 4–6: the families
`T`, `U`, `V`, `W` and their normalizations.  §4.1, pp. 6–7: the Hilbert transform (4.1), `P(1)`–`P(6)`,
the Hilbert transform of the line.  §4.2, pp. 7–8: the generalized Hilbert kernels (4.2), their
symbols (4.3), `𝓗_p` (4.4)–(4.5).  §5, pp. 9–14: the Radon transform, (5.1), Lemmas 5.1–5.2,
Propositions 5.3–5.5, (5.4)–(5.13).  §6, pp. 15–16: Example 6.1, (6.1)–(6.6).  No other version of the
paper is in the corpus.

The setting: `R_{0,m}` (`EuclideanCliffordAlgebra m`) on `ℝ^m = EuclideanSpace ℝ (Fin m)`, the Radon
transform `R[f](n, s) = ∫_{n^⊥} f(sn + y) dy` over the hyperplane `⟨x, n⟩ = s`, `|n| = 1`
(`radonTransform`, `ClassicalAnalysis/Fourier/HyperplaneRadon.lean`; `cliffordRadon` in the coordinates
`e_A`), and on Schwartz functions `radonSchwartz`, `R[f](n, ·) = F⁻¹[q ↦ F[f](qn)]`; the
Hilbert transform of the line `𝓗_{u→s}[g] = i(1/π) Pv(1/u) ∗ g`, `(1/π) Pv(1/u) = (1/π)U*_{−1}`
(`uStar ℝ 1 (-1)`, `temperedConvolve`); the Clifford-valued kernels `H` (`hilbertFamily`), `H_p`
(`hilbertPFamily`), `T_{−m−p,p}`, `U_{−m−p,p}`, `V_{−m−p,p}`, `W_{−m−p,p}` (the normalized families
of [BDKD06], [BDKD06b] times `Γ(p/2)/π^{p/2}`, resp. `Γ((p + 1)/2)/π^{(p+1)/2}`, [BDKD05bb]) read
through every linear functional `ℓ` on `R_{0,m}`, and their convolution with `f = ∑_J f_Je_J`,
`ℓ((A ∗ f)(x)) = ∑_{I,J} ℓ(e_Ie_J)(A_I ∗ f_J)(x)` (`cliffordConvolveAt`).  §§2–4 are read as in
[BDKD05bb] and [BDKD06] (`Literature/BrackxEtAl2005GeneralizedHilbertTransforms.lean`,
`Literature/BrackxEtAl2006FourierSpectra.lean`), whose statements are restated here with this
paper's pages.

Where the formal statement departs from the paper:

* the paper's `𝓗[f] = ē₀(H ∗ f)` in `R_{0,m+1}` is read in the CK model of [BDKD05bb]: `𝓗 = H ∗` with
  the symbol `iω`, so that `ē₀` drops from (5.3), (5.9), (6.1), (6.4)–(6.5);
* "a suitable function `f`" of Propositions 5.3–5.5 is `f = ∑_J f_Je_J` with complex Schwartz
  coordinates whose Fourier transforms have compact support off the origin: then every `A ∗ f_J` is
  a Schwartz function (`exists_schwartz_temperedConvolve`), the hyperplane integrals converge and the
  central slice theorem applies, which is the paper's proof; Lemmas 5.1–5.2 are stated for
  integrable, resp. Schwartz, functions with values in any complex normed space (the complexified
  Clifford algebra in coordinates), Lemma 5.2 (i) and (5.1) for Clifford-valued functions;
* Lemma 5.2 (iii) and (5.13) are read through `ℓ`, the Clifford product of `f₁ ∗ f₂` as
  `∑_{I,J} ℓ(e_Ie_J) u_I ∗ v_J`, and `P_p(∂)f_A` as the Schwartz function `g` with
  `F[g] = (2πi)ᵖP_pF[f_A]`;
* Deans' formula (5.4) is stated for a real spherical harmonic `S_p = h|_{S^{m−1}}`
  (`radialMulSolidHarmonic`, `g(|x|)|x|^{−p}h(x)`), a continuous `g` with `r^{m−1}g(r)` integrable on
  `(0, ∞)` and `m ≥ 3`, for almost every `s` (the Radon transform of an integrable function being
  defined almost everywhere); Clifford-valued `S_p` (as `ω̄` in Proof 2) by linearity in each
  coordinate.  The paper applies it to the non-integrable `H`, where (5.6)–(5.7) are proved directly;
* (5.6) is stated for `m ≥ 3`: at `m = 2`, `ν = 0` and `C₁⁰ ≡ 0`, so that (5.4)–(5.6) divide by
  `C₁⁰(1) = 0` (Deans' quotient `C_p^ν/C_p^ν(1)` is then read as its limit, the Chebyshev polynomial);
  (5.7) is proved directly, for every `m ≥ 2`, from the Radon transform of the Riesz kernel
  (`radonTransform_vectorRieszKernel`), (5.6) by the integral `I` of the paper;
* (5.8), "reinterpreting the result as a convolution kernel in `u`", is stated as the principal value
  of `R[H](n, ·)` against test functions, with [BDS04]'s `⟨Pv 1/u, φ⟩`;
* in the odd case of Proposition 5.4, `W`, the paper prints `ωP_p(ω)ω − (m − 2)/p P_p(ω)`, `ω` not
  bound there, for `nP_p(n)n − (m − 2)/p P_p(n)`; it is read with `n`;
* Example 6.1 is about a function outside `L²`: (6.3) is stated for the plane wave as a tempered
  distribution, (6.4) and the formula after it as the distributional identity `⟨f, 𝓗ᵗφ⟩ =
  ⟨i(a/|a|)f, φ⟩` on the test functions `φ` with Fourier transform in `C_c^∞(ℝ^m ∖ {0})`
  (`𝓗ᵗφ = −H ∗ φ`, `H` odd), (6.5) as the symbol of `𝓗` on the line `vn`, and the support statement
  as the equivalence `vn = a ⟺ v = ⟨a, n⟩, a ∧ n = 0`;
* (5.12) and the closing chain of Proof 2 of Proposition 5.5 combine (4.5), (5.3) and (5.13) and are
  not stated separately; Proof 2 of Proposition 5.3 is stated in its displayed results (5.5)–(5.8)
  and the integral `I`, Proposition 5.3 itself by the Fourier route of Proof 1.

Not stated: Radon's two-dimensional form of §5;
the `L²` boundedness of the four convolutions of §4.2 beyond the bounded symbols (4.3); the remarks
that `𝓗_p` fulfills `P(1)` and the generalizations not `P(4)`–`P(6)`; §1's commentary.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDKD07]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian Convolution
open scoped ComplexInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis.BDKD07

/-! ### §1: introduction (pp. 1–2) -/

/-- **[BDKD07, §1], p. 1**: the Hilbert transform of the line, `𝓗[f] = (1/π) Pv ∫ f(y)/(x − y) dy`, as the operator `H = i𝓗` on `L²(ℝ)`, the multiplier `sgn ξ` -/
theorem section_1_hilbert_line {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hV : finrank ℝ V = 1) {v : V}
    (hv : ‖v‖ = 1) :
    (∀ f : Lp ℂ 2 (volume : Measure V),
      lineHilbertL2 V v f = Complex.I • rieszTransformL2 V v f) ∧
      (∀ f : 𝓢(V, ℂ), (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
        temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar V v (-1)) f y) ∧
      (∀ f, lineHilbertL2 V v (lineHilbertL2 V v f) = f) ∧
      (∀ f g, ⟪lineHilbertL2 V v f, g⟫ = ⟪f, lineHilbertL2 V v g⟫) ∧
      ∀ f, ‖lineHilbertL2 V v f‖ = ‖f‖ :=
  lineHilbertL2_properties hV hv

/-- **[BDKD07, §1], p. 1**: the Riesz transforms `R_j = (2/a_{m+1}) Pv (x_j − y_j)/|x − y|^{m+1} ∗` on Schwartz functions, the components of Horváth's `𝓗 = ∑ e_jR_j` -/
theorem section_1_riesz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) :
    (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
      temperedConvolve (((Real.Gamma ((finrank ℝ V + 1) / 2) /
        Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y :=
  rieszTransformL2_toLp v f

/-! ### §2: Clifford analysis (pp. 3–4) -/

/-- **[BDKD07, §2], p. 3**: `⟨x, y⟩ = −½(xy + yx)`, i.e. `xy + yx = −2⟨x, y⟩` -/
theorem section_2_inner {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDKD07, §2], p. 3**: `x² = −⟨x, x⟩ = −|x|²` -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDKD07, §2], p. 3**: `x̄ = −x` for a vector -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDKD07, §2], p. 3**: `E = (1/a_m) x̄/|x|^m` is the fundamental solution of `∂` -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m :=
  distributionalDirac_cliffordOfFun_fundamentalSolution hm

/-- **[BDKD07, §2], p. 3**: `(∂f)‾ = −f̄∂`, so `f` is left monogenic iff `f̄` is right monogenic -/
theorem section_2_conj_dirac {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) :=
  smoothRightDirac_cliffordConj hf

/-- **[BDKD07, §2], p. 3**: `−∂² = Δ` -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDKD07, §2], p. 3**: a monogenic function is harmonic and smooth -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDKD07, §2], p. 3**: `∂ = ω∂_r + (1/r)∂_ω` in spherical coordinates -/
theorem section_2_dirac_spherical {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BDKD07, §2], p. 4**: `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²`, as `r²Δ = (E + Γ)(m − 2 + E − Γ)` -/
theorem section_2_laplace_spherical {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    euclideanNormSq x • smoothLaplacian f x =
      smoothEuler (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x +
        smoothAngular (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x :=
  euclideanNormSq_smul_smoothLaplacian hf x

/-- **[BDKD07, §2], p. 4**: `P_p = ∂S_{p+1}` is monogenic for a harmonic `S_{p+1}`: `∂P_p = −ΔS_{p+1} = 0`. -/
theorem section_2_monogenic {m : ℕ} {S : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hS : CliffordSmooth S) (hΔ : smoothLaplacian S = 0) : smoothDirac (smoothDirac S) = 0 := by
  rw [smoothDirac_sq hS, hΔ, neg_zero]

/-- **[BDKD07, §2], p. 4**: through inversion, `Q_p(x) = x̄P_p(x)/|x|^{m+2p}` (here `a_m⁻¹Q_p`, the
inversion `I*P_p = E(x)P_p(x/|x|²)` of [DSS92]) is left monogenic in the complement of the origin and
homogeneous of degree `−m + 1 − p`. -/
theorem section_2_outer {n k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    IsOuterSphericalMonogenic k (smoothInversion (cliffordPolynomialRealize n P)) :=
  isOuterSphericalMonogenic_smoothInversion hP

/-- **[BDKD07, §2], p. 4**: `F[∂_j f](y) = 2πiy_j F[f](y)`, in each direction -/
theorem section_2_fourier_dirac {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (v : V) (T : 𝓢'(V, ℂ)) :
    𝓕 (∂_{v} T) = (2 * Real.pi * Complex.I) • innerCoordMul V v (𝓕 T) :=
  fourier_lineDerivOp_eq_innerCoordMul v T

/-- **[BDKD07, §2], p. 4**: `2πi F[x_j f] = −∂_j F[f]`, in each direction (from the left and the right alike, the factor `x_j` being scalar) -/
theorem section_2_fourier_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (v : V) (T : 𝓢'(V, ℂ)) :
    ∂_{v} (𝓕 T) = 𝓕 (-(2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ
      (inner ℝ · v) T) :=
  TemperedDistribution.lineDerivOp_fourier_eq T v

/-- **[BDKD07, §2], p. 4**: `F[δ] = 1` -/
theorem section_2_fourier_delta {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    𝓕 (TemperedDistribution.delta (0 : V)) = volume.toTemperedDistribution :=
  TemperedDistribution.fourier_delta_zero

/-- **[BDKD07, §2], p. 4**: `F[1] = δ` -/
theorem section_2_fourier_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    𝓕 (volume.toTemperedDistribution : 𝓢'(V, ℂ)) = TemperedDistribution.delta 0 :=
  fourier_volume_eq_delta

/-! ### §3: four families of Clifford distributions (pp. 4–6) -/

/-- **[BDKD07, §3], p. 5**: the finite part `⟨Fp x₊^μ, φ⟩ = lim_{ε→0⁺}(∫_ε^∞ x^μφ + ⋯)` for `−n − 1 < μ < −n` (or `n = 0`, `μ > −1`) -/
theorem section_3_finite_part {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) :=
  tendsto_finitePart hφ hc h1 h2

/-- **[BDKD07, §3], p. 5**: `Fp x₊^μ` coincides with `x₊^μ` for `Re μ > −1` and is holomorphic in `ℂ ∖ {−1, −2, …}` with simple poles (here at `−n − 1`) -/
theorem section_3_holomorphic {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∀ μ : ℂ, -1 < μ.re → DifferentiableAt ℂ
        (fun μ : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) μ) ∧
      (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
        DifferentiableAt ℂ (finitePartCont fun x => (φ x : ℂ)) μ) ∧
      (∀ μ : ℂ, -1 < μ.re → finitePartCont (fun x => (φ x : ℂ)) μ =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) ∧
      (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
        finitePartCont (fun x => (φ x : ℂ)) μ = finitePart N μ φ) ∧
      ∀ n : ℕ, Tendsto (fun μ : ℂ => (μ + n + 1) * finitePartCont (fun x => (φ x : ℂ)) μ)
        (𝓝[≠] (-(n : ℂ) - 1))
        (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n φ 0 : ℝ) : ℂ)))) :=
  finitePartCont_ofReal hφ hc

/-- **[BDKD07, §3], p. 5**: `T*_{λ,p} = π^{(λ+m)/2+p}T_{λ,p}/Γ((λ+m)/2+p)`, coordinate `bₖ` -/
theorem section_3_tStar {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_of_ne hb hφ hcs hm k hs

/-- **[BDKD07, §3], p. 5**: `T*_{−m−2p−2l,p}`, coordinate `bₖ` -/
theorem section_3_tStar_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_exceptional hb hφ hcs hm k l

/-- **[BDKD07, §3], p. 5**: `U*_{λ,p} = π^{(λ+m+1)/2+p}U_{λ,p}/Γ((λ+m+1)/2+p)`, coordinate `ℓ` -/
theorem section_3_uStar {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalUStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalU m p P b s φ) : ℂ) :=
  hP.sphericalUStarCoord_testSchwartz_ofReal hφ hcs hb hm ℓ hs

/-- **[BDKD07, §3], p. 5**: `U*_{−m−2p−2l−1,p}`, coordinate `ℓ` -/
theorem section_3_uStar_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalUStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (euclideanCliffordGenerator i * b k)) : ℝ) : ℂ) :=
  hP.sphericalUStarCoord_testSchwartz_exceptional hφ hcs hb hm ℓ l

/-- **[BDKD07, §3], p. 5**: `V*_{λ,p}`, coordinate `ℓ` -/
theorem section_3_vStar {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalVStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalV m p P b s φ) : ℂ) :=
  hP.sphericalVStarCoord_testSchwartz_ofReal hφ hcs hb hm ℓ hs

/-- **[BDKD07, §3], p. 5**: `V*_{−m−2p−2l−1,p}`, coordinate `ℓ` -/
theorem section_3_vStar_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalVStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (b k * euclideanCliffordGenerator i)) : ℝ) : ℂ) :=
  hP.sphericalVStarCoord_testSchwartz_exceptional hφ hcs hb hm ℓ l

/-- **[BDKD07, §3], p. 5**: `W*_{λ,p}`, coordinate `ℓ` -/
theorem section_3_wStar {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalWStarCoord m p P ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (ℓ (sphericalMonogenicW m p P s φ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_of_ne hφ hcs hm ℓ hs

/-- **[BDKD07, §3], p. 5**: `W*_{−m−2p−2l,p}`, coordinate `ℓ` -/
theorem section_3_wStar_exceptional {m p : ℕ} (hm : 0 < m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalWStarCoord m p P ℓ (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 2) * ((p + l + 1).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) :
          ℝ) : ℂ) * (((-1) ^ (p + l + 1) *
            hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_exceptional' hφ hcs hm ℓ l

/-! ### §4.1: the classical Hilbert transform (pp. 6–7) -/

/-- **[BDKD07, (4.1)], p. 6**: `H = (2/a_{m+1}) Pv ω̄/r^m = −(2/a_{m+1})U*_{−m,0}`, in coordinates -/
theorem equation_4_1_kernel {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ)) φ =
      -(Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
        normalizedRadialUCoord m j (-(m : ℝ)) φ :=
  hilbertKernel_eq_normalizedRadialUCoord j φ

/-- **[BDKD07, P(1)], p. 6**: `𝓗` is translation invariant, `𝓗[f(· − t)](x) = 𝓗[f](x − t)`, for the principal value `hilbertTransform` -/
theorem property_1 {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (t x : EuclideanPoint m) :
    hilbertTransform m (fun y => f (y - t)) x = hilbertTransform m f (x - t) :=
  hilbertTransform_comp_sub f t x

/-- **[BDKD07, P(2)], p. 6**: `H` is homogeneous of degree `−m` -/
theorem property_2_homogeneous {m : ℕ} {a : ℝ} (ha : 0 < a) (x : EuclideanPoint m) :
    hilbertKernel m (a • x) = (a ^ m)⁻¹ • hilbertKernel m x :=
  hilbertKernel_smul ha x

/-- **[BDKD07, P(2)], p. 6**: `𝓗` is dilation invariant, `𝓗[f(a·)](x) = 𝓗[f](ax)` for `a > 0`, on Clifford-valued test functions -/
theorem property_2 {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) {a : ℝ} (ha : 0 < a)
    (x : EuclideanPoint m) :
    hilbertTransform m (fun y => f (a • y)) x = hilbertTransform m f (a • x) :=
  hilbertTransform_comp_smul hm hf hfc ha x

/-- **[BDKD07, P(3)], p. 6**: the Fourier symbol of the Hilbert kernel is the bounded function `F[H] = iω`, read through `ℓ` -/
theorem property_3 {m : ℕ} (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (hilbertFamily m ℓ))
      (fun ξ => Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) :=
  isFunctionDist_fourier_hilbertFamily hm ℓ

/-- **[BDKD07, P(3)–P(5)], p. 6**: `𝓗` is bounded on `L₂`: its components `R_j` are bounded, skew-adjoint, commute and `∑ⱼ R_j² = −1` -/
theorem property_3_L2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    (∀ (v : V) (f : Lp ℂ 2 (volume : Measure V)), ‖rieszTransformL2 V v f‖ ≤ ‖v‖ * ‖f‖) ∧
      (∀ (v : V) (f g : Lp ℂ 2 (volume : Measure V)),
        ⟪rieszTransformL2 V v f, g⟫ = -⟪f, rieszTransformL2 V v g⟫) ∧
      (∀ (v w : V) (f : Lp ℂ 2 (volume : Measure V)),
        rieszTransformL2 V v (rieszTransformL2 V w f) =
          rieszTransformL2 V w (rieszTransformL2 V v f)) ∧
      ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (f : Lp ℂ 2 (volume : Measure V)),
        ∑ i, rieszTransformL2 V (b i) (rieszTransformL2 V (b i) f) = -f :=
  rieszTransformL2_properties

/-- **[BDKD07, P(4)], p. 6**: `𝓗² = 1`, on the symbol `(iω)² = 1` -/
theorem property_4 {m : ℕ} {x : EuclideanPoint m} (hx : x ≠ 0) :
    iVec (unitDirection x) * iVec (unitDirection x) = 1 :=
  iVec_unitDirection_mul_self hx

/-- **[BDKD07, §4.1], p. 6**: the Cauchy kernel is the fundamental solution of the Cauchy–Riemann operator (at `p = 0`; the `(p)`-kernels `E∂ᵖ` of [BDeS05] in general) -/
theorem section_4_1_cauchy {m : ℕ} (p : ℕ) :
    ckDistributionalDirac m ((ckDistributionalSpatialRightDirac m)^[p]
        (ckOfFun (ckFundamentalSolution m))) =
      (ckDistributionalSpatialRightDirac m)^[p] (ckDelta m) :=
  ckDistributionalDirac_cauchyKernelDiracPow p

/-- **[BDKD07, P(6)], p. 7**: `C(0±, x) = ±½δ + ē₀½H`, on Clifford-valued test functions -/
theorem property_6 {m : ℕ} (hm : 1 ≤ m)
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

/-- **[BDKD07, §4.1], p. 7**: the Hilbert transform of the line `𝓗_{y→x}[f] = i(H ∗ f)`,
`H(t) = (1/π) Pv(1/t) = (1/π)U*_{−1}`, has the Fourier symbol `sgn(x)`, on Schwartz functions. -/
theorem section_4_1_line (g : 𝓢(ℝ, ℂ)) (s : ℝ) :
    Complex.I * temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1)) g s =
      𝓕⁻ (fun q : ℝ => ((q / |q| : ℝ) : ℂ) * 𝓕 g q) s :=
  lineHilbert_eq_fourierInv g s

/-! ### §4.2: generalized Hilbert transforms (pp. 7–8) -/

/-- **[BDKD07, (4.2)], p. 7**: `T_{−m−p,p} = Fp P_p(ω)/r^m = Pv P_p(ω)/r^m` -/
theorem equation_4_2_T {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicT_principalValue hp hm hφ hcs ℓ

/-- **[BDKD07, (4.2)], p. 7**: `U_{−m−p,p} = Pv ωP_p(ω)/r^m` -/
theorem equation_4_2_U {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
            ∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicU_principalValue hm hpm hφ hcs ℓ

/-- **[BDKD07, (4.2)], p. 7**: `V_{−m−p,p} = Pv P_p(ω)ω/r^m` -/
theorem equation_4_2_V {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicV_principalValue hm hpm hφ hcs ℓ

/-- **[BDKD07, (4.2)], p. 7**: `W_{−m−p,p} = Pv ωP_p(ω)ω/r^m` -/
theorem equation_4_2_W {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
            (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - p) φ))) :=
  tendsto_dual_sphericalMonogenicW_principalValue hp hm hP hφ hcs ℓ

/-- **[BDKD07, (4.2)], p. 7**: `Pv S_{p+1}(ω)/r^m = −(U_{−m−p,p} + V_{−m−p,p})/(2(p + 1))` -/
theorem section_4_2_S {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalMonogenicU m p P (-(m : ℝ) - p) φ + sphericalMonogenicV m p P (-(m : ℝ) - p) φ =
        (-2 * ((p : ℝ) + 1) * c) • (1 : EuclideanCliffordAlgebra m) :=
  hP.exists_tendsto_scalar_principalValue_U_add_V hm hpm hS hSs hSh hφ hcs

/-- **[BDKD07, (4.2)], p. 7**: `Pv ωS_{p+1}(ω)/r^m = −(W_{−m−p,p} − T_{−m−p,p})/(2(p + 1))` -/
theorem section_4_2_omegaS {m p : ℕ} (hm : 0 < m) (hp : 2 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous (p - 1) P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∃ c : Fin m → ℝ, (∀ j, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (((euclideanNorm y)⁻¹ • y) j * S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 (c j))) ∧
      (-(1 / (2 * (p : ℝ)))) • (sphericalMonogenicW m (p - 1) P (-(m : ℝ) - p + 1) φ -
        sphericalMonogenicT m (p - 1) P (-(m : ℝ) - p + 1) φ) =
        ∑ j, c j • euclideanCliffordGenerator j :=
  tendsto_sphericalHarmonicU_principalValue hm hp hP hS hSs hSh hφ hcs

/-- **[BDKD07, (4.3)], p. 8**: `F[T_{−m−p,p}] = i^{−p}π^{m/2}Γ(p/2)/Γ((m + p)/2) P_p(ω)` -/
theorem equation_4_3_T {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (∑ k, P k x • euclideanCliffordGenerator k)) fun x =>
      (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) * ℓ (∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_T hm hp ℓ

/-- **[BDKD07, (4.3)], p. 8**: `F[U_{−m−p,p}] = i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) ωP_p(ω)` -/
theorem equation_4_3_U {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        ∑ k, P k x • euclideanCliffordGenerator k)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_U hm ℓ

/-- **[BDKD07, (4.3)], p. 8**: `F[V_{−m−p,p}] = i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) P_p(ω)ω` -/
theorem equation_4_3_V {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ ((∑ k, P k x • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
        ℓ ((∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  hP.hasPrincipalValueFourier_V hm ℓ

/-- **[BDKD07, (4.3)], p. 8**: `F[W_{−m−p,p}] = i^{−p−2}π^{m/2}pΓ(p/2)/((m + p)Γ((m + p)/2))(ωP_p(ω)ω − (m − 2)/p P_p(ω))` -/
theorem equation_4_3_W {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x))
      fun x => (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) +
          ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_W hm hp ℓ

/-- **[BDKD07, §4.2], p. 8**: `H_p = (2/a_{m+1,p}) Fp ω̄P_p(ω)/r^{m+p} = −(2/a_{m+1,p})U*_{−m−2p,p}` has `F[H_p] = −(2/a_{m+1,p}) i^{−p−1}U*_{0,p}` -/
theorem section_4_2_fourier_Hp {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (hilbertPFamily m p P b ℓ) =
      (-(2 / (cauchyConst (m + 1) p : ℂ)) * (-Complex.I) ^ (p + 1)) •
        sphericalUStarCoord m p P b ℓ 0 :=
  hP.fourier_hilbertPFamily hb hm ℓ

/-- **[BDKD07, §4.2], p. 8**: `𝓗_p` is a bounded operator `W₂ⁿ → W₂^{n−p}`, `n ≥ p` (the Sobolev norms on the Fourier side) -/
theorem section_4_2_sobolev {m p n : ℕ} (hm : 0 < m) (hpn : p ≤ n) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ C, 0 ≤ C ∧ ∀ (u : Finset (Fin m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
      (û : Finset (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ),
      (∀ J, IsFunctionDist (𝓕 (u J)) (û J)) →
      (∀ J, MemLp (fun ξ => (sobolevWeight n ξ : ℂ) * û J ξ) 2) →
      ∃ W : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
        IsCliffordConvolution m (hilbertPFamily m p P b) (cliffordOfCoords m u) W ∧
        (∀ ℓ', TemperedDistribution.MemSobolev ((n : ℝ) - p) 2 (W ℓ')) ∧
        ∃ ŵ : EuclideanSpace ℝ (Fin m) → ℂ, IsFunctionDist (𝓕 (W ℓ)) ŵ ∧
          eLpNorm (fun ξ => (sobolevWeight ((n : ℝ) - p) ξ : ℂ) * ŵ ξ) 2 ≤
            ENNReal.ofReal C * ∑ J, eLpNorm (fun ξ => (sobolevWeight n ξ : ℂ) * û J ξ) 2 :=
  hP.hilbertPFamily_conv_sobolev_bound hb hm (by exact_mod_cast hpn) ℓ

/-- **[BDKD07, (4.5)], p. 8**: `𝓗_p[f] = 𝓗[P_p(∂)f]`, as the kernel identity `H P_p(∂) = H_p` -/
theorem equation_4_5 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) :
    polyDerivRight m P b p (hilbertFamily m) = hilbertPFamily m p P b :=
  hP.polyDerivRight_hilbertFamily hb hm

/-- **[BDKD07, §4.2], p. 8**: `𝓗_p` fulfills `P(6)`: `C_p(0±, x) = ±½P_p(∂)δ(x) + ē₀½H_p(x)`, in the CK model (no `ē₀`), read through `ℓ`, on every Schwartz function -/
theorem section_4_2_property_6 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ +
        (1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) ∧
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ) +
        (1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) :=
  hP.tendsto_ckGeneralizedCauchyKernel hb hm ℓ φ

/-! ### §5: the Clifford Radon transform (pp. 9–14) -/

/-- **[BDKD07, §5], p. 9**: `R[f](n, s) = ∫ δ(⟨x, n⟩ − s) f(x) dV(x)`, read as the integral over the
hyperplane `⟨x, n⟩ = s` (`radonTransform`): for integrable `f`, almost every section is integrable,
`s ↦ R[f](n, s)` is integrable and `∫ R[f](n, s) ds = ∫ f`. -/
theorem section_5_radon {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : V} (hn : ‖n‖ = 1) {f : V → F} (hf : Integrable f) :
    (∀ᵐ s : ℝ, Integrable fun y : (ℝ ∙ n)ᗮ => f (s • n + y)) ∧
      Integrable (radonTransform n f) ∧ ∫ s, radonTransform n f s = ∫ x, f x :=
  ⟨ae_integrable_radonTransform_slice hn hf, integrable_radonTransform hn hf,
    integral_radonTransform hn hf⟩

/-- **[BDKD07, §5], p. 9**: the real linearity `R[af + bg] = aR[f] + bR[g]`, for Clifford-valued
functions with integrable hyperplane sections. -/
theorem section_5_linear {m : ℕ} {n : EuclideanSpace ℝ (Fin m)}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} {s : ℝ}
    (hf : Integrable fun y : (ℝ ∙ n)ᗮ => euclideanCliffordCoordinateEquiv m (f (s • n + y)))
    (hg : Integrable fun y : (ℝ ∙ n)ᗮ => euclideanCliffordCoordinateEquiv m (g (s • n + y)))
    (a b : ℝ) :
    cliffordRadon m n (fun x => a • f x + b • g x) s =
      a • cliffordRadon m n f s + b • cliffordRadon m n g s :=
  cliffordRadon_add_smul hf hg a b

/-- **[BDKD07, (5.1)], p. 9**: `R[∑_A e_Af_A](n, s) = ∑_A e_A R[f_A](n, s)`. -/
theorem equation_5_1 {m : ℕ} {n : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} {s : ℝ}
    (hf : Integrable fun y : (ℝ ∙ n)ᗮ => euclideanCliffordCoordinateEquiv m (f (s • n + y))) :
    cliffordRadon m n f s = ∑ A, radonTransform n (fun x => euclideanCliffordCoordinateEquiv m (f x) A)
      s • euclideanCliffordBasis m A :=
  cliffordRadon_eq_sum hf

/-- **[BDKD07, Lemma 5.1, (5.2)], p. 9**: the central slice theorem
`F[f](un) = F_{s→u}[R[f](n, s)](u)`, for integrable `f` with values in any complex normed space
(the complexified Clifford algebra in coordinates, for instance). -/
theorem lemma_5_1 {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {n : V} (hn : ‖n‖ = 1) {f : V → F} (hf : Integrable f) (u : ℝ) :
    𝓕 (radonTransform n f) u = 𝓕 f (u • n) :=
  fourier_radonTransform hn hf u

/-- **[BDKD07, Lemma 5.2 (i)], p. 10**: `R[f(x + t)](n, s) = R[f(x)](n, s + ⟨t, n⟩)`. -/
theorem lemma_5_2_i {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (t : EuclideanSpace ℝ (Fin m))
    (s : ℝ) :
    cliffordRadon m n (fun x => f (x + t)) s = cliffordRadon m n f (s + ⟪t, n⟫_ℝ) :=
  cliffordRadon_comp_add hn f t s

/-- **[BDKD07, Lemma 5.2 (ii)], p. 10**: `R[∂_{x_j}f](n, s) = n_j ∂_s R[f](n, s)`, for Schwartz `f`
with values in any complex Banach space (the complexified Clifford algebra in coordinates). -/
theorem lemma_5_2_ii {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), F)) (j : Fin m) (s : ℝ) :
    radonTransform n ⇑(∂_{EuclideanSpace.single j (1 : ℝ)} f : 𝓢(EuclideanSpace ℝ (Fin m), F)) s =
      n j • deriv (radonTransform n f) s :=
  radonTransform_lineDerivOp_single hn f j s

/-- **[BDKD07, Lemma 5.2 (iii)], p. 10**: `R[f₁ ∗ f₂](n, s) = (R[f₁](n, ·) ∗ R[f₂](n, ·))(s)` for
Clifford-valued Schwartz functions `f₁ = ∑_I u_Ie_I`, `f₂ = ∑_J v_Je_J`, read through `ℓ`:
`ℓ(f₁ ∗ f₂) = ∑_{I,J} ℓ(e_Ie_J) u_I ∗ v_J`. -/
theorem lemma_5_2_iii {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    (u v : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (fun x => ∑ I : Finset (Fin m) × Finset (Fin m),
        (ℓ (euclideanCliffordBasis m I.1 * euclideanCliffordBasis m I.2) : ℂ) *
          (⇑(u I.1) ⋆[ContinuousLinearMap.mul ℂ ℂ] ⇑(v I.2)) x) s =
      ∑ I : Finset (Fin m) × Finset (Fin m),
        (ℓ (euclideanCliffordBasis m I.1 * euclideanCliffordBasis m I.2) : ℂ) *
          (radonTransform n (u I.1) ⋆[ContinuousLinearMap.mul ℂ ℂ] radonTransform n (v I.2)) s :=
  radonTransform_cliffordConvolution hn u v ℓ s

/-- **[BDKD07, Proposition 5.3, (5.3)], p. 10**: `R[𝓗[f]](n, s) = i ē₀ n 𝓗_{u→s}[R[f](n, u)](s)`,
`𝓗_{u→s} = i(1/π) Pv(1/u) ∗`, for `f = ∑_J f_Je_J` with Schwartz coordinates whose Fourier transforms
have compact support off the origin, read through `ℓ`, in the CK model (no `ē₀`):
`ℓ(R[H ∗ f](n, s)) = i ∑_J ℓ(ne_J) 𝓗_{u→s}[R[f_J](n, u)](s)`. -/
theorem proposition_5_3 {m : ℕ} (hm : 0 < m) {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hu0 : ∀ J, (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (cliffordConvolveAt m (hilbertFamily m) u ℓ) s =
      Complex.I * ∑ J, (ℓ (vecAt m n * euclideanCliffordBasis m J) : ℂ) *
        (Complex.I * temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1))
          (radonSchwartz n hn (u J)) s) :=
  radonTransform_cliffordConvolveAt_hilbertFamily hm hn hu hu0 ℓ s

/-- **[BDKD07, Proof 1 of Proposition 5.3], pp. 10–11**: in frequency space,
`F_{s→q}[R[𝓗[f]](n, s)](q) = ē₀ F[H ∗ f](qn) = ē₀ (i n sgn(q)) F[f](qn)`, read through `ℓ` (no
`ē₀`). -/
theorem proposition_5_3_proof_1 {m : ℕ} (hm : 0 < m) {n : EuclideanSpace ℝ (Fin m)}
    (hn : ‖n‖ = 1) {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hu0 : ∀ J, (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (q : ℝ) :
    𝓕 (radonTransform n (cliffordConvolveAt m (hilbertFamily m) u ℓ)) q =
      Complex.I * ((q / |q| : ℝ) : ℂ) *
        ∑ J, (ℓ (vecAt m n * euclideanCliffordBasis m J) : ℂ) * 𝓕 (u J) (q • n) :=
  fourier_radonTransform_cliffordConvolveAt_hilbertFamily hm hn hu hu0 ℓ q

/-- **[BDKD07, (5.4)], p. 11**, Deans' formula [Deans 1983, §4.3]: for `S_p = h|_{S^{m−1}}`, `h` a
solid harmonic of degree `p`, `ν = (m − 2)/2`, `m ≥ 3`, and a continuous radial part `g` with
`r^{m−1}g(r)` integrable, `R[g(r)S_p(ω)](n, s) = a_{m−1} S_p(n)/C_p^ν(1)
∫_{|s|}^∞ r^{2ν} g(r) C_p^ν(s/r)(1 − s²/r²)^{ν−1/2} dr` for almost every `s`. -/
theorem equation_5_4 {m p : ℕ} (hm : 3 ≤ m) {g : ℝ → ℝ} (hg : Continuous g)
    (hgi : IntegrableOn (fun r => r ^ (m - 1) * g r) (Set.Ioi 0))
    {h : MvPolynomial (Fin m) ℝ} (hh : h ∈ scalarHarmonicSubmodule m p) (η : unitSphere m) :
    ∀ᵐ s : ℝ, radonTransform (η : EuclideanSpace ℝ (Fin m)) (radialMulSolidHarmonic m p g h) s =
      (sphereMeasure (m - 1)).real Set.univ * polyEval h (η : EuclideanSpace ℝ (Fin m)) /
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) p).eval 1 *
        ∫ r in Set.Ioi |s|, r ^ (m - 2) * g r *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) p).eval (s / r) *
            (1 - s ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) :=
  ae_radonTransform_radialMulSolidHarmonic hm hg hgi hh η

/-- **[BDKD07, (5.5)], p. 11**: `C₁^ν(t) = −(m − 2)/(m − 1) (1 − t²)^{1/2−ν} d/dt[(1 − t²)^{ν+1/2}]`,
`ν = (m − 2)/2`, `|t| < 1`, Rodrigues' formula for the Gegenbauer polynomial of degree `1`. -/
theorem equation_5_5 {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : |t| < 1) :
    (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval t =
      -(((m : ℝ) - 2) / ((m : ℝ) - 1)) * (1 - t ^ 2) ^ (1 / 2 - ((m : ℝ) - 2) / 2) *
        deriv (fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2 + 1 / 2)) t :=
  gegenbauerPolynomial_one_eval_eq_rodrigues hm ht

/-- **[BDKD07, (5.6)], p. 11**: `R[H](n, u) = (2/a_{m+1}) a_{m−1} n̄/C₁^ν(1)
∫_{|u|}^∞ r^{−2}C₁^ν(u/r)(1 − u²/r²)^{ν−1/2} dr`, `u ≠ 0`, for `m ≥ 3` (Deans' formula (5.4) at
`g(r) = r^{−m}`, `S₁(ω) = ω̄`). -/
theorem equation_5_6 {m : ℕ} (hm : 3 ≤ m) {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) {u : ℝ}
    (hu : u ≠ 0) :
    cliffordRadon m n (fun x => hilbertKernel m (euclideanSpaceEquiv m x)) u =
      (2 / (sphereMeasure (m + 1)).real Set.univ * (sphereMeasure (m - 1)).real Set.univ /
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval 1 *
        ∫ r in Set.Ioi |u|, (r ^ 2)⁻¹ * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (u / r) *
          (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2)) • -vecAt m n :=
  cliffordRadon_hilbertKernel_eq_gegenbauer hm hn hu

/-- **[BDKD07, Proof 2 of Proposition 5.3], pp. 11–12**: the integral of (5.6),
`I = ∫_{|u|}^∞ r^{−2}C₁^ν(u/r)(1 − u²/r²)^{ν−1/2} dr = (m − 2)/(m − 1) · 1/u`, for `u > 0` and, by
`C₁^ν(−t) = −C₁^ν(t)`, for `u < 0`. -/
theorem proposition_5_3_proof_2 {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : u ≠ 0) :
    ∫ r in Set.Ioi |u|, (r ^ 2)⁻¹ * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (u / r) *
        (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) =
      ((m : ℝ) - 2) / (((m : ℝ) - 1) * u) :=
  integral_Ioi_gegenbauer_one hm hu

/-- **[BDKD07, Proof 2 of Proposition 5.3], p. 12**: the symmetry relation
`R[g](n, u) = R[g](−n, −u)`. -/
theorem section_5_symmetry {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : V} (g : V → F) (u : ℝ) :
    radonTransform (-n) g (-u) = radonTransform n g u :=
  radonTransform_neg g u

/-- **[BDKD07, (5.7)], p. 12**: `R[H](n, u) = n̄ (1/π)(1/u)` for `u ≠ 0`, `m ≥ 2`. -/
theorem equation_5_7 {m : ℕ} (hm : 2 ≤ m) {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) {u : ℝ}
    (hu : u ≠ 0) :
    cliffordRadon m n (fun x => hilbertKernel m (euclideanSpaceEquiv m x)) u =
      (Real.pi * u)⁻¹ • -vecAt m n :=
  cliffordRadon_hilbertKernel hm hn hu

/-- **[BDKD07, (5.8)], p. 12**: `R[H](n, u) = n̄ (1/π) Pv(1/u)` as a convolution kernel in `u`: against
every real test function `φ`, `(∫_{−∞}^{−ε} + ∫_ε^∞) R[H](n, u)φ(u) du → n̄ (1/π)⟨Pv 1/u, φ⟩`,
`⟨Pv 1/u, φ⟩ = ∫₀^∞ (φ(u) − φ(−u))/u du`, read through `ℓ`. -/
theorem equation_5_8 {m : ℕ} (hm : 2 ≤ m) {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => (∫ u in Set.Iic (-ε),
        ℓ (cliffordRadon m n (fun x => hilbertKernel m (euclideanSpaceEquiv m x)) u) * φ u) +
        ∫ u in Set.Ioi ε,
          ℓ (cliffordRadon m n (fun x => hilbertKernel m (euclideanSpaceEquiv m x)) u) * φ u)
      (𝓝[>] 0) (𝓝 (ℓ (-vecAt m n) * (1 / Real.pi) * ∫ u in Set.Ioi 0, (φ u - φ (-u)) / u)) :=
  tendsto_cliffordRadon_hilbertKernel_principalValue hm hn ℓ hφ hc

/-- **[BDKD07, Proposition 5.4], p. 12, `T`**: for `T_{−m−p,p} = Γ(p/2)/π^{p/2} T*_{−m−p,p}`
(`= Pv P_p(ω)/r^m`, (4.2)), `R[T_{−m−p,p} ∗ f](n, s) = i^{−p}π^{m/2}Γ(p/2)/Γ((m + p)/2) P_p(n)
R[f](n, s)` for even `p` and `… P_p(n) 𝓗_{u→s}[R[f](n, u)](s)` for odd `p`, read through `ℓ`. -/
theorem proposition_5_4_T {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hu0 : ∀ J, (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    (Even p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
          sphericalTStarDual m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ p * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (polyAt m P b n * euclideanCliffordBasis m J) : ℂ) * radonTransform n (u J) s) ∧
    (Odd p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
          sphericalTStarDual m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ p * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (polyAt m P b n * euclideanCliffordBasis m J) : ℂ) *
            (Complex.I * temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1))
              (radonSchwartz n hn (u J)) s)) :=
  hP.radonTransform_cliffordConvolveAt_tStar hb hm hn hu hu0 ℓ s

/-- **[BDKD07, Proposition 5.4], p. 12, `U`**: for `U_{−m−p,p} = Γ((p + 1)/2)/π^{(p+1)/2}
U*_{−m−p,p}`, `R[U_{−m−p,p} ∗ f](n, s) = i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) nP_p(n)
𝓗_{u→s}[R[f](n, u)](s)` for even `p` and `… nP_p(n) R[f](n, s)` for odd `p`, read through `ℓ`. -/
theorem proposition_5_4_U {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hu0 : ∀ J, (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    (Even p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
          sphericalUStarCoord m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 1) * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (vecAt m n * polyAt m P b n * euclideanCliffordBasis m J) : ℂ) *
            (Complex.I * temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1))
              (radonSchwartz n hn (u J)) s)) ∧
    (Odd p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
          sphericalUStarCoord m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 1) * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (vecAt m n * polyAt m P b n * euclideanCliffordBasis m J) : ℂ) *
            radonTransform n (u J) s) :=
  hP.radonTransform_cliffordConvolveAt_uStar hb hm hn hu hu0 ℓ s

/-- **[BDKD07, Proposition 5.4], p. 12, `V`**: for `V_{−m−p,p} = Γ((p + 1)/2)/π^{(p+1)/2}
V*_{−m−p,p}`, `R[V_{−m−p,p} ∗ f](n, s) = i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) P_p(n)n
𝓗_{u→s}[R[f](n, u)](s)` for even `p` and `… P_p(n)n R[f](n, s)` for odd `p`, read through `ℓ`. -/
theorem proposition_5_4_V {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hu0 : ∀ J, (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    (Even p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
          sphericalVStarCoord m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 1) * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (polyAt m P b n * vecAt m n * euclideanCliffordBasis m J) : ℂ) *
            (Complex.I * temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1))
              (radonSchwartz n hn (u J)) s)) ∧
    (Odd p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
          sphericalVStarCoord m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 1) * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (polyAt m P b n * vecAt m n * euclideanCliffordBasis m J) : ℂ) *
            radonTransform n (u J) s) :=
  hP.radonTransform_cliffordConvolveAt_vStar hb hm hn hu hu0 ℓ s

/-- **[BDKD07, Proposition 5.4], p. 12, `W`**: for `W_{−m−p,p} = Γ(p/2)/π^{p/2} W*_{−m−p,p}`, `p ≥ 1`,
`R[W_{−m−p,p} ∗ f](n, s) = i^{−p−2}π^{m/2}pΓ(p/2)/((m + p)Γ((m + p)/2))
(nP_p(n)n − (m − 2)/p P_p(n)) R[f](n, s)` for even `p` and `… 𝓗_{u→s}[R[f](n, u)](s)` for odd `p`,
read through `ℓ` (the odd case printed with `ω` for `n`). -/
theorem proposition_5_4_W {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hu0 : ∀ J, (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    (Even p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
          sphericalWStarCoord m p P ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 2) * ((Real.pi ^ ((m : ℝ) / 2) * (p * Real.Gamma ((p : ℝ) / 2)) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
          ∑ J, (ℓ ((vecAt m n * polyAt m P euclideanCliffordGenerator n * vecAt m n -
            (((m : ℝ) - 2) / p) • polyAt m P euclideanCliffordGenerator n) *
              euclideanCliffordBasis m J) : ℂ) * radonTransform n (u J) s) ∧
    (Odd p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
          sphericalWStarCoord m p P ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 2) * ((Real.pi ^ ((m : ℝ) / 2) * (p * Real.Gamma ((p : ℝ) / 2)) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
          ∑ J, (ℓ ((vecAt m n * polyAt m P euclideanCliffordGenerator n * vecAt m n -
            (((m : ℝ) - 2) / p) • polyAt m P euclideanCliffordGenerator n) *
              euclideanCliffordBasis m J) : ℂ) *
            (Complex.I * temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1))
              (radonSchwartz n hn (u J)) s)) :=
  hP.radonTransform_cliffordConvolveAt_wStar hm hp hn hu hu0 ℓ s

/-- **[BDKD07, proof of Proposition 5.4], p. 13**: in frequency space,
`F_{s→q}[R[K ∗ f](n, s)](q) = F[K ∗ f](qn) = (F[K] F[f])(qn)`, for each coordinate `K` of the kernels,
`F[K] = σ` smooth off the origin, and `F[f]` with compact support off the origin. -/
theorem proposition_5_4_proof_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : V} (hn : ‖n‖ = 1)
    {K : 𝓢'(V, ℂ)} {σ : V → ℂ} (hK : IsFunctionDist (𝓕 K) σ) (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ)
    {f : 𝓢(V, ℂ)} (hfc : HasCompactSupport ⇑(𝓕 f : 𝓢(V, ℂ)))
    (hf0 : (0 : V) ∉ tsupport ⇑(𝓕 f : 𝓢(V, ℂ))) (q : ℝ) :
    𝓕 (radonTransform n (temperedConvolve K f)) q = σ (q • n) * 𝓕 f (q • n) :=
  fourier_radonTransform_temperedConvolve hn hK hσ hfc hf0 q

/-- **[BDKD07, proof of Proposition 5.4], p. 13**: `Fp |q|₊^{−p}P_p(qn) = (sgn q)ᵖP_p(n)`, for `P_p`
homogeneous of degree `p` and `|n| = 1`: `|qn|^{−p}P_p(qn) = |q|^{−p}qᵖ P_p(n)`. -/
theorem proposition_5_4_proof {m p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) (q : ℝ) :
    (‖q • n‖ ^ p)⁻¹ • polyAt m P b (q • n) = ((|q| ^ p)⁻¹ * q ^ p) • polyAt m P b n :=
  inv_norm_pow_smul_smul hn hP.polyAt_smul p q

/-- **[BDKD07, Proposition 5.5, (5.9)], p. 14**: `R[𝓗_p[f]](n, s) = i ē₀ n P_p(n) ∂ₛᵖ
𝓗_{u→s}[R[f](n, u)](s)`, `𝓗_p[f] = ē₀H_p ∗ f`, read through `ℓ` (no `ē₀`). -/
theorem proposition_5_5 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hu0 : ∀ J, (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (cliffordConvolveAt m (hilbertPFamily m p P b) u ℓ) s =
      Complex.I * ∑ J, (ℓ (vecAt m n * polyAt m P b n * euclideanCliffordBasis m J) : ℂ) *
        iteratedDeriv p (fun t => Complex.I * temperedConvolve
          (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1)) (radonSchwartz n hn (u J)) t) s :=
  hP.radonTransform_cliffordConvolveAt_hilbertPFamily hb hm hn hu hu0 ℓ s

/-- **[BDKD07, (5.10)], p. 14**: `F_{s→q}[R[𝓗_p[f]](n, s)](q) = i^{p+1}(2π)ᵖ ē₀ U_{0,p}(qn) F[f](qn)`,
`U_{0,p}(ξ) = ωP_p(ξ)`, read through `ℓ` (no `ē₀`). -/
theorem equation_5_10 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hu0 : ∀ J, (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (q : ℝ) :
    𝓕 (radonTransform n (cliffordConvolveAt m (hilbertPFamily m p P b) u ℓ)) q =
      ∑ J, Complex.I * (2 * Real.pi * Complex.I) ^ p *
        (ℓ (hilbertPSymbol m P b (q • n) * euclideanCliffordBasis m J) : ℂ) * 𝓕 (u J) (q • n) :=
  hP.fourier_radonTransform_cliffordConvolveAt_hilbertPFamily hb hm hn hu hu0 ℓ q

/-- **[BDKD07, (5.11)], p. 14**: `U_{0,p}(qn) = nP_p(n) qᵖ sgn(q)`, `|n| = 1` (the next step of
(5.11) fails, `equation_5_11_printed`). -/
theorem equation_5_11 {m p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) (q : ℝ) :
    hilbertPSymbol m P b (q • n) = (q ^ p * (q / |q|)) • (vecAt m n * polyAt m P b n) :=
  hP.hilbertPSymbol_smul hn q

/-- **[BDKD07, (5.13)], p. 14**: `R[P_p(∂)f](n, u) = P_p(n) ∂ᵤᵖ R[f](n, u)`, read through `ℓ`:
`ℓ(P_p(∂)f) = ∑_{k,A} ℓ(bₖe_A) Pₖ(∂)f_A`, `Pₖ(∂)f_A` the Schwartz function `g_{k,A}` with
`F[g_{k,A}] = (2πi)ᵖPₖ F[f_A]`. -/
theorem equation_5_13 {m p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    {g : ι → Finset (Fin m) → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hg : ∀ k A ξ, 𝓕 (g k A) ξ = (2 * Real.pi * Complex.I) ^ p *
      (P k (euclideanSpaceEquiv m ξ) : ℂ) * 𝓕 (u A) ξ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (fun x => ∑ k, ∑ A, (ℓ (b k * euclideanCliffordBasis m A) : ℂ) * g k A x) s =
      ∑ A, (ℓ (polyAt m P b n * euclideanCliffordBasis m A) : ℂ) *
        iteratedDeriv p (radonTransform n (u A)) s :=
  hP.radonTransform_polyDeriv hn hg ℓ s

/-! ### §6: an illustrative example (pp. 15–16) -/

/-- **[BDKD07, (6.1)], p. 15**: `F[𝓗[f]] = i ē₀ ω F[f]`, `m > 1`, as `H ∗ f = F⁻¹[iω F[f]]` on Schwartz
functions, read through `ℓ` (no `ē₀`). -/
theorem equation_6_1 {m : ℕ} (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (y : EuclideanSpace ℝ (Fin m)) :
    temperedConvolve (hilbertFamily m ℓ) f y = 𝓕⁻ (fun ξ =>
      Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ)) * 𝓕 f ξ) y :=
  temperedConvolve_eq_fourierInv_of_isFunctionDist (isFunctionDist_fourier_hilbertFamily hm ℓ) f y

/-- **[BDKD07, Example 6.1, (6.3)], p. 15**: `F[exp(2πi⟨a, x⟩)](y) = δ(y − a)`, the plane wave read as a
tempered distribution. -/
theorem equation_6_3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {a : V} {T : 𝓢'(V, ℂ)}
    (hT : IsFunctionDist T fun x => Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I)) :
    𝓕 T = TemperedDistribution.delta a :=
  fourier_eq_delta_of_isFunctionDist_exp hT

/-- **[BDKD07, Example 6.1, (6.4) and the formula after it], p. 15**: `𝓗[f] = i ē₀ (a/|a|) f` for
`f = exp(2πi⟨a, x⟩)`, as distributions: `⟨f, 𝓗ᵗφ⟩ = ⟨i(a/|a|)f, φ⟩`, `𝓗ᵗφ = −H ∗ φ`, for every
test function `φ` whose Fourier transform has compact support off the origin, read through `ℓ`
(no `ē₀`). -/
theorem example_6_1 {m : ℕ} (hm : 0 < m) (a : EuclideanSpace ℝ (Fin m))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hφ0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) :
    -∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) *
        temperedConvolve (hilbertFamily m ℓ) φ x =
      ∫ x, Complex.I * (ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) *
        Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) * φ x :=
  integral_planeWave_mul_temperedConvolve_hilbertFamily hm a ℓ hφc hφ0

/-- **[BDKD07, Example 6.1, (6.5)], p. 15**: on the line `vn`, the symbol of `𝓗` is
`i ē₀ n sgn(v)`, read through `ℓ` (no `ē₀`): `F[𝓗f](vn) = i n sgn(v) F[f](vn)`. -/
theorem equation_6_5 {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) (v : ℝ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Complex.I * ((‖v • n‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m (v • n)) : ℂ)) =
      Complex.I * ((v / |v| : ℝ) : ℂ) * (ℓ (vecAt m n) : ℂ) :=
  hilbertSymbol_smul hn v ℓ

/-- **[BDKD07, Example 6.1], p. 16**: `vn − a = 0 ⟺ v = ⟨a, n⟩ and a ∧ n = 0`, `a ∧ n = ½(an − na)`. -/
theorem example_6_1_support {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    (a : EuclideanSpace ℝ (Fin m)) (v : ℝ) :
    v • n = a ↔ v = ⟪a, n⟫_ℝ ∧ (1 / 2 : ℝ) • (vecAt m a * vecAt m n - vecAt m n * vecAt m a) = 0 :=
  smul_eq_iff_wedge hn a v

/-- **[BDKD07, (6.6)], p. 16**: for `a = vn`: `sgn(v) = sgn(⟨a, n⟩) = ⟨a, n⟩/|⟨a, n⟩| = −n a/|a|`. -/
theorem equation_6_6 {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) (v : ℝ) :
    v / |v| = ⟪v • n, n⟫_ℝ / |⟪v • n, n⟫_ℝ| ∧
      (v / |v|) • (1 : EuclideanCliffordAlgebra m) =
        -(‖v • n‖⁻¹ • (vecAt m n * vecAt m (v • n))) :=
  sign_eq_neg_vecAt_mul_vecAt hn v

/-- **[BDKD07, Example 6.1], p. 16**: substituting (6.6) in (6.5), `n sgn(v) = a/|a|` for `a = vn`,
`v ≠ 0`, so that `F[𝓗f](vn) = i ē₀ (a/|a|) δ(y − a)`, which corresponds with (6.4). -/
theorem example_6_1_closing {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1) {v : ℝ}
    (hv : v ≠ 0) :
    (v / |v|) • vecAt m n = vecAt m (‖v • n‖⁻¹ • (v • n)) :=
  sign_smul_vecAt_eq hn hv

/-! ### Errata -/

/-- **[BDKD07, §2], p. 4, as printed**: the outer spherical monogenics `Q_p(ω) = ωP_p(ω)`, the
restriction of `Q_p(x) = x̄P_p(x)/|x|^{m+2p}`, fail: the restriction is `−ωP_p(ω)` (repeated from
[BDKD05bb, §2], `CliffordAnalysis.BDKD05b.section_2_outer_b_printed`). -/
theorem section_2_outer_printed :
    ¬ ∀ n k : ℕ, ∀ P ∈ homogeneousMonogenicSubmodule n k, ∀ u : EuclideanPoint n,
      euclideanNorm u = 1 →
      (euclideanNorm u ^ (n + 2 * k))⁻¹ •
          (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) u) *
            cliffordPolynomialRealize n P u) =
        CliffordAlgebra.ι (euclideanQuadraticForm n) u * cliffordPolynomialRealize n P u :=
  not_outerSphericalMonogenic_restrict_printed

/-- **[BDKD07, (5.11)], p. 14, as printed**: `q^p sgn(q) = q^p F_{s→q}[H(s)](q)`, i.e. `F[H] = sgn`
for the line kernel `H = (1/π) Pv(1/s)`, fails: its symbol is `−i sgn(q)` (as Proof 1 of
Proposition 5.3 states, `section_4_1_line`); against `f = F⁻¹β`, `β` a bump about `1`, the two would
give `∫ sgn β = −i ∫ sgn β`, while `∫ sgn β > 0`.  The next step of the proof, `F[∂ˢᵖH]F[R f] =
F[∂ˢᵖ𝓗_{u→s}[R f]]`, is off by the factor `i` of `𝓗_{u→s} = i(H ∗ ·)`, and the two slips cancel in
(5.9). -/
theorem equation_5_11_printed :
    ¬ IsFunctionDist (𝓕 ((((1 / Real.pi : ℝ) : ℂ)) • uStar ℝ 1 (-1)))
      (fun q : ℝ => ((q / |q| : ℝ) : ℂ)) :=
  not_isFunctionDist_fourier_hilbert_line_sign_printed

/-- **[BDKD07, (6.2)], p. 15, as printed**: `F[𝓗[f]](t) = i sgn(t) F[f](t)` for `m = 1` fails:
`𝓗_{y→x} = i(H ∗ ·)`, `H = (1/π) Pv(1/t)`, has the symbol `sgn(t)` (`section_4_1_line`, as §4.1, p. 7,
states and (6.5) uses); against `f = F⁻¹β` at `0` the two would give `∫ sgn β = i ∫ sgn β`. -/
theorem equation_6_2_printed :
    ¬ ∀ (g : 𝓢(ℝ, ℂ)) (s : ℝ),
      Complex.I * temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1)) g s =
        𝓕⁻ (fun q : ℝ => Complex.I * ((q / |q| : ℝ) : ℂ) * 𝓕 g q) s :=
  not_forall_lineHilbert_eq_fourierInv_printed

end CliffordAnalysis.BDKD07
