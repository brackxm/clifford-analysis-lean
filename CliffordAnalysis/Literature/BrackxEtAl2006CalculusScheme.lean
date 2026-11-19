/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.LogFundamental
public import CliffordAnalysis.Hardy.DiracEigenHardyModes
public import CliffordAnalysis.Harmonic.MonogenicModule
public import CliffordAnalysis.Spherical.NormalizedRadialDistributions

/-!
# [BDKDE06]: A calculus scheme for Clifford distributions

F. Brackx, B. De Knock, H. De Schepper and D. Eelbode, "A calculus scheme for Clifford
distributions," *Tokyo Journal of Mathematics* 29 (2006), no. 2, 495–513
(doi:10.3836/tjm/1170348181, Zbl 1126.46027).  Read in the authors' preprint "Dancing Clifford
distributions" (18 pp., numbered 1–18) and its LaTeX source, whose page numbers are the ones cited
here, and in a second compilation of the same text (26 pp., double spaced, PDF dated 26 February
2005, filed under the published title), which numbers its results Propositions 1–4, Definitions
1–2, Corollary 1 and Remarks 1–2 for the 18-page preprint's Propositions 4.1, 4.2, 5.1, 7.1,
Definitions 4.3, 5.2, Corollary 4.5 and Remarks 4.4, 5.3, with the same equation numbers.  The
published version was not read; zbMATH's review quotes the preprint's abstract.

The paper is the third version of [BDKDE04]: its text is that of [BDKDE04b] (§§1–8) with the typing
errors corrected, the introduction's paragraph on the "dance", the picture of the two families
and their operators at the end of §6, and the printed `J^λ[I^μ[f]] = I^{λ+μ}[f]` of [BDKDE04b,
Remark 4.4 (ii)] corrected to `J^{λ+μ}[f]`.  Its results are stated here, cited by the 18-page
preprint, each proved by the declaration that proves [BDKDE04]'s or [BDKDE04b]'s, or [BDS04]'s,
[BDeS04b]'s, [BDeS05]'s, where the paper recalls them.

§1, pp. 1–2: introduction.  §2, pp. 2–3: Clifford analysis.  §3, pp. 3–5: `T*_λ`, `U*_λ`, the
Riesz potentials `𝒫_T^γ` ((3.1)), `𝒫_U^γ`, `I^γ`, `J^γ`, properties (i)–(iv).  §4, pp. 5–9: the sets
`Φ_m`, `S_{m,1}`, `S_{m,2}`, `Ψ₃`, `Ψ₄`, `Ω` and Riesz's `R_α` (p. 6), Proposition 4.1 ((4.2), p. 6)
with comments A–D (p. 7), Proposition 4.2 ((4.3), p. 7), (4.4)–(4.5), Definition 4.3 ((4.6)–(4.7)),
Remark 4.4, Corollary 4.5 (p. 8, its proof pp. 8–9).  §5, pp. 9–10: Proposition 5.1 (p. 9), (5.8),
Definition 5.2 ((5.9)–(5.12)), Remark 5.3 (p. 10).  §6, pp. 11–12: `T_λU_0 = U_λ`, `F[U_0]`, the
Hilbert transforms and the four convolution operators (p. 11), the four multiplication operators,
the operators as members of the families, the picture (p. 12).  §7, pp. 12–16: the kernel of `∂^μ`
(p. 13); §7.1, p. 13: `μ = 1, …, m − 1`, (7.13)–(7.14); §7.2, pp. 13–15: odd `m`, (7.15)–(7.16)
(p. 13), even `m`, Proposition 7.1 ((7.17)–(7.19)) and (7.20) (p. 14), (7.21) (p. 15); §7.3,
pp. 15–16: `μ ∉ ℕ`, (7.22) (p. 15), `C_T`, `C_U`, `E_μ` (p. 16); §7.4, p. 16: `μ = −m − k`.  §8,
pp. 16–17: historical comment, Riesz's and Horváth's kernels.

The setting is that of `Literature/BrackxEtAl2004ComplexDiracPowers.lean` ([BDKDE04]): `ℝ^m` is a
finite-dimensional real inner product space `V`, `m = finrank ℝ V ≥ 1`; `T*_λ = tStar V λ`, the
coordinate of `U*_λ` in the direction `v` is `uStar V v λ` ([BDeS04b],
`ClassicalAnalysis/NormalizedRadial/Fourier.lean`), every complex `λ`; `c_m(α, β) = convConst V α β`;
`Ω = convOmegaSet m`; the convolutions of Definition 4.3 are `ttConv`, `utConv`, `uuConv`; Riesz's
`R_γ` and the kernel of `J^γ` are `rieszKernel V γ`, `rieszKernelJ V v γ` (`rieszStar` at real `γ`);
`𝓗 = hilbertKernelStar V v`, `𝓗∂ = hilbertDiracKernelStar V`, `iω = iomegaStar V v`, `r = rStar V`;
`z^±_μ = zPlus μ`, `zMinus μ`, `a_μ = powConstA V μ`, `b_μ = powConstB V μ`, the kernel of `∂^μ` has
scalar part `diracPowScalar V μ` and vector part `diracPowVector V v μ`; `C_T = fundConstT V μ`,
`C_U = fundConstU V μ`; `p_{2k} = pEven m k`, `p_{2k+1} = pOdd m k`, `q_{2k} = qEven m k`,
`q_{2k+1} = qOdd m k` (`ClassicalAnalysis/PotentialTheory/LogFundamental.lean`).  §2 and the non-normalized
displays of §7.1 are those of [BDS04] (`Literature/BrackxEtAl2004SphericalMeans.lean`): the Clifford
algebra `R_{0,m}` over `EuclideanPoint m`, `T_λ`, `U_λ` as `radialFinitePart m λ`,
`radialFinitePartCoord m j λ` on real test functions.

Where the formal statement departs from the paper:

* the departures of [BDKDE04] and [BDKDE04b], in the same statements: genuine convolutions and
  products are read on the Fourier side (`ClassicalAnalysis/DistributionTheory/TemperedProduct.lean`), the
  convolution `W = S ∗ T` being genuine when `F W = F S · F T` is a genuine product, which is §5's
  `⟨F(f)·F(g), φ⟩ = ⟨F(f ∗ g), φ⟩`; Proposition 4.1 where `c_m(α, β)` is finite, comment C for every
  `β` with `c_m(−m − 2k, β) = π^{m/2}∏_{j<k}(j − β/2)/Γ(m/2 + k)`; Definitions 4.3 and 5.2 for every
  `(α, β)` with mathlib's `Γ`; Corollary 4.5 for `∂` in a direction (`∂^l` is its iterate);
  Clifford-valued identities through their scalar part, bivector part and vector components;
  Proposition 5.1's products other than `T*_α · T*_β` under the hypothesis their proof gives,
  `(−β − m + 1, −α − m) ∈ Ω` (resp. the analogues), not the printed `(−α − m, −β − m) ∈ Ω`; the
  powers `∂^μ` as the convolution operators of their kernel, `∂^μE = δ` for natural `μ` as
  `(−Δ)ˡE = δ`, resp. `(−Δ)ˡ(−∑ᵢ ∂ᵢEᵢ) = δ`; §7.3 ("at least formally", abstract) genuinely for
  `|Re μ| < m` and formally, with the convolutions of Definition 4.3; the logarithmic fundamental
  solutions of Proposition 7.1 by their pairings, for every `q` (so for the printed `q_k`), with
  Proposition 7.1's `E_{m+2k−1}`, `k ≥ 1`, written `E_{m+2k+1}`, `k ≥ 0`, and the recurrences
  (7.20)–(7.21) stated for the closed forms (7.19); §7.4's `E_{−m−k}` through `T*_{−m−2l}`,
  `U*_{−m−2l−1}` as multiples of `(−Δ)ˡδ`, `∂(−Δ)ˡδ`;
* §5's `⟨F(f ∗ g), φ⟩ = ⟨f ∗ g, F⁻¹φ⟩` holds for the Hermitian pairing `⟨T, φ⟩ = T(φ̄)`, which the
  paper does not fix; it is not stated;
* §6: `T_λU_0 = U_λ` is stated for normalized distributions, `T*_λ · U*_0 = c_m(−λ − m, −m − 1)
  U*_λ`, a genuine product for `Re λ > −m` (the library has no `T_λ`, `U_λ` for complex `λ`); the
  Hilbert transforms "genuine as long as `Re λ ≤ 2`" are stated genuine for `Re λ < 0`, and their
  analytic continuation to `ℂ ∖ ℕ` with the convolutions of Definition 4.3 (`λ ∉ ℕ` is where these
  are defined), the identities then holding for every `λ` with mathlib's `Γ`; likewise the
  Hilbert–Dirac transforms; `∂δ ∗ X = ∂X` and `Δδ ∗ X = ΔX` are the derivatives of §3; `𝓗 = J⁰`
  is stated on the kernels; `𝓗∂ = ∂𝓗` as the scalar part `−∑ᵢ ∂ᵢ𝓗ᵢ` of `∂𝓗` and its bivector part;
  `F[U_0]` in the direction `v` on Schwartz functions and, with the principal value, in
  coordinates on real test functions ([BDeS04b, Example 1]);
* §7.3: the four terms of `∂^μE_μ` are stated without the common factors `(1 ± e^{iπμ})/2`, `C_T`,
  `C_U`; the printed `C_T(μ, m)`, `C_U(μ, m)` of the display after (7.22) are `C_T(m, μ)`,
  `C_U(m, μ)`; the second line of the kernel of `∂^μ` (`2^μ/π^{m/2} Fp |x|^{−μ−m}[…]`) is `T*_s =
  π^{(s+m)/2}/Γ((s+m)/2) Fp r^s`, [BDeS04b] (`tStar_testSchwartz_eq_finitePartCont`);
* §§4, 8: Riesz's `R_α` as the function `Γ((m − α)/2)/(2^απ^{m/2}Γ(α/2)) |x|^{α−m}` for `Re α > 0`;
  `R_α ∗ R_β = R_{α+β}` genuinely for `Re α, Re β, Re (α + β) < m` (the paper: for all `(α, β)`,
  citing Riesz); Horváth's `N⃗_α = −∇R_{α+1}` for real `α ≠ m − 1`, its formula as a function for
  `Re α > 0`, and `N⃗_α ∗ N⃗_β = −R_{α+β}` with the scalar product as `∑ᵢ J_{α,i} ∗ J_{β,i}`,
  `N⃗_γ = −J_γ`.

Not stated:

* definitions: `T*_λ`, `U*_λ`, `Σ⁽⁰⁾`, `Σ⁽¹⁾`, `𝒫_T^γ`, `𝒫_U^γ`, `I^γ`, `J^γ`, `Ω` and its parts,
  Definitions 4.3 and 5.2, `∂^μ`, `C_T`, `C_U`, `p_k`, `q_k`, `E_{−m−k}`, `∂^{−m−k}`;
* background cited from sources the library does not formalize: Riesz's `R_{m+2l}` with `A_{m,l}`
  and his formula `R_α ∗ R_β = R_{α+β}` off the genuine range; Helgason's Proposition 2.36
  (comment A; the convolution is proved here);
* the proofs' intermediate displays ((4.3), the quotients in Corollary 4.5's proof, (5.8), the
  equivalences in Proposition 7.1's proof), which the statements contain;
* commentary: §1, the paper's description of §2's notions (the basis `e_A`, `k`-vectors, `x ∧ y`,
  the definition of monogenicity), the "pole" remarks on `I^γ`, `J^γ`, `R_α`, `N⃗_α`, comment B's
  "not `L₁^loc` anymore", the remark after Definition 5.2, the picture of §6, §7.3's closing
  summary, §8's remarks that `F[R_{−2l}]`, `F[R_{m+2l}]` are no Riesz kernels and that the
  convolution with `N⃗_α` gives the vectorial Riesz potentials.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).  All seven are errors of
[BDKDE04] or [BDKDE04b] that the paper keeps: the coefficients of `iω` and `r` on `T*`, `U*` (§6,
p. 12), the sign of `Δδ` (§6, p. 12), and `E_m`, `p₀` without their powers of `π` (§7.2, p. 14);
their witnesses are [BDKDE04]'s.

This file is [BDKDE06]'s reference key.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

open ClassicalAnalysis

namespace CliffordAnalysis.BDKDE06

/-! ### §2: Clifford analysis, pp. 2–3 -/

/-- **[BDKDE06, §2], p. 2**: for a vector `x`, `x² = x • x = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDKDE06, §2], p. 2**: for vectors, `x • y = −⟨x, y⟩ = ½(xy + yx)`: `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDKDE06, §2], p. 2**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDKDE06, §2], p. 3**: `Eₘ(x) = (1/a_m) x̄/|x|^m` is the fundamental solution of the Dirac
operator, `∂Eₘ = δ`. -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m :=
  distributionalDirac_cliffordOfFun_fundamentalSolution hm

/-- **[BDKDE06, §2], p. 3**: `(∂f)‾ = f̄∂̄ = −f̄∂`, so that `f` is left monogenic iff `f̄` is right
monogenic: `f̄∂ = −(∂f)‾`. -/
theorem section_2_conj_dirac {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) :=
  smoothRightDirac_cliffordConj hf

/-- **[BDKDE06, §2], p. 3**: the Dirac operator factorizes the Laplace operator, `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDKDE06, §2], p. 3**: a monogenic function in `Ω` is harmonic in `Ω`. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-! ### §3: the distributions `T*_λ`, `U*_λ`, pp. 3–5 -/

/-- **[BDKDE06, (3.1)], p. 4**: for `Re γ > 0`, `𝒫_T^γ[f] = T*_{γ−m} ∗ f = π^{γ/2}/Γ(γ/2) ∫ |x −
u|^{γ−m} f(u) dV(u)`. -/
theorem section_3_riesz_first_kind {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {γ : ℂ} (hγ : 0 < γ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (γ - finrank ℝ V)) f y =
      (π : ℂ) ^ (γ / 2) * (Complex.Gamma (γ / 2))⁻¹ *
        ∫ u, (‖y - u‖ : ℂ) ^ (γ - finrank ℝ V) * f u :=
  temperedConvolve_tStar_sub_finrank hγ f y

/-- **[BDKDE06, §3], p. 4**: `𝒫_T^{−2l}[f] = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡ f`. -/
theorem section_3_riesz_first_kind_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (-(finrank ℝ V : ℂ) - 2 * l)) f y =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] f) y) :=
  temperedConvolve_tStar_neg_sub_two_mul l f y

/-- **[BDKDE06, §3], p. 4**: `𝒫_T^γ = 2^γπ^{(γ+m)/2}/Γ((m − γ)/2) I^γ` for `γ ≠ m + 2k`, `I^γ` the
convolution with Riesz's kernel `R_γ`. -/
theorem section_3_riesz_first_kind_I {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {γ : ℂ} (h : Complex.Gamma ((finrank ℝ V - γ) / 2) ≠ 0) :
    tStar V (γ - finrank ℝ V) =
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V) / 2) * (Complex.Gamma ((finrank ℝ V - γ) / 2))⁻¹) •
        rieszKernel V γ :=
  tStar_eq_smul_rieszKernel h

/-- **[BDKDE06, §3], p. 4**: `γ ↦ 𝒫_T^γ[f]` is entire. -/
theorem section_3_riesz_first_kind_entire {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (f : 𝓢(V, ℂ)) (y : V) :
    Differentiable ℂ (fun γ : ℂ => temperedConvolve (tStar V (γ - finrank ℝ V)) f y) :=
  differentiable_temperedConvolve_tStar f y

/-- **[BDKDE06, §3], p. 5**: for `Re γ > 0`, `𝒫_U^γ[f] = U*_{γ−m} ∗ f = π^{(γ+1)/2}/Γ((γ+1)/2) ∫ |x
− u|^{γ−m} ω(x − u) f(u) dV(u)`, in the direction `v`. -/
theorem section_3_riesz_second_kind {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {γ : ℂ} (hγ : 0 < γ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (γ - finrank ℝ V)) f y =
      (π : ℂ) ^ ((γ + 1) / 2) * (Complex.Gamma ((γ + 1) / 2))⁻¹ *
        ∫ u, (‖y - u‖ : ℂ) ^ (γ - finrank ℝ V) * ((⟪y - u, v⟫_ℝ / ‖y - u‖ : ℝ) : ℂ) * f u :=
  temperedConvolve_uStar_sub_finrank v hγ f y

/-- **[BDKDE06, §3], p. 5**: `𝒫_U^{−2l−1}[f] = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂^{2l+1}f`, in
the direction `v`. -/
theorem section_3_riesz_second_kind_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1)) f y =
      -(((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} f)) y)) :=
  temperedConvolve_uStar_neg_sub_two_mul_sub_one l v f y

/-- **[BDKDE06, §3], p. 5**: `𝒫_U^γ = −2^γπ^{(γ+m+1)/2}/Γ((m − γ + 1)/2) J^γ` for
`γ ≠ m + 2k + 1`, `J^γ` the convolution with `rieszKernelJ`, in the direction `v`. -/
theorem section_3_riesz_second_kind_J {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {γ : ℂ} (h : Complex.Gamma ((finrank ℝ V - γ + 1) / 2) ≠ 0) :
    uStar V v (γ - finrank ℝ V) =
      (-((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V + 1) / 2) *
        (Complex.Gamma ((finrank ℝ V - γ + 1) / 2))⁻¹)) • rieszKernelJ V v γ :=
  uStar_eq_smul_rieszKernelJ v h

/-- **[BDKDE06, §3], p. 5**: `γ ↦ 𝒫_U^γ[f]` is entire. -/
theorem section_3_riesz_second_kind_entire {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    Differentiable ℂ (fun γ : ℂ => temperedConvolve (uStar V v (γ - finrank ℝ V)) f y) :=
  differentiable_temperedConvolve_uStar v f y

/-- **[BDKDE06, §3], p. 5**: `λ ↦ T*_λ` and `λ ↦ U*_λ` are holomorphic into `S′`: on each Schwartz
`φ`, entire. -/
theorem section_3_holomorphic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun s => tStar V s φ) ∧ Differentiable ℂ (fun s => uStar V v s φ) :=
  ⟨differentiable_tStar φ, differentiable_uStar v φ⟩

/-- **[BDKDE06, §3 (i)], p. 5**: `x T*_λ = (λ + m)/(2π) U*_{λ+1}`, in the direction `v`. -/
theorem section_3_i_x_tStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    innerCoordMul V v (tStar V s) = ((s + (finrank ℝ V : ℂ)) / (2 * π)) • uStar V v (s + 1) :=
  innerCoordMul_tStar v s

/-- **[BDKDE06, §3 (i)], p. 5**: `x U*_λ = −T*_{λ+1}`, the scalar part `∑ᵢ xᵢU*ᵢ = T*_{λ+1}`. -/
theorem section_3_i_x_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (uStar V (b i) s) = tStar V (s + 1) :=
  sum_innerCoordMul_uStar b s

/-- **[BDKDE06, §3 (i)], p. 5**: `x U*_λ = U*_λ x`, the bivector part. -/
theorem section_3_i_x_uStar_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (s : ℂ) :
    innerCoordMul V u (uStar V v s) = innerCoordMul V v (uStar V u s) :=
  innerCoordMul_uStar_comm u v s

/-- **[BDKDE06, §3 (ii)], p. 5**: `∂T*_λ = λU*_{λ−1}`, in the direction `v`. -/
theorem section_3_ii_dirac_tStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) : ∂_{v} (tStar V s) = s • uStar V v (s - 1) :=
  lineDerivOp_tStar v s

/-- **[BDKDE06, §3 (ii)], p. 5**: `∂U*_λ = U*_λ∂ = −2πT*_{λ−1}`, the scalar part. -/
theorem section_3_ii_dirac_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, ∂_{b i} (uStar V (b i) s) = (2 * π : ℂ) • tStar V (s - 1) :=
  sum_lineDerivOp_uStar b s

/-- **[BDKDE06, §3 (ii)], p. 5**: `∂U*_λ = U*_λ∂`, the bivector part. -/
theorem section_3_ii_dirac_uStar_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (s : ℂ) : ∂_{u} (uStar V v s) = ∂_{v} (uStar V u s) :=
  lineDerivOp_uStar_comm u v s

/-- **[BDKDE06, §3 (iii)], p. 5**: `ΔT*_λ = 2πλT*_{λ−2}`. -/
theorem section_3_iii_laplacian_tStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (s : ℂ) : Δ (tStar V s) = (2 * π * s) • tStar V (s - 2) :=
  laplacian_tStar s

/-- **[BDKDE06, §3 (iii)], p. 5**: `ΔU*_λ = 2π(λ − 1)U*_{λ−2}`. -/
theorem section_3_iii_laplacian_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) : Δ (uStar V v s) = (2 * π * (s - 1)) • uStar V v (s - 2) :=
  laplacian_uStar v s

/-- **[BDKDE06, §3 (iv)], p. 5**: `F[T*_λ] = T*_{−λ−m}`; as `λ ↦ −λ − m` is a bijection of `ℂ`, the
Fourier transform maps the family `𝒯` onto itself (§5, p. 9; §8, p. 16). -/
theorem section_3_iv_fourier_tStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (s : ℂ) : 𝓕 (tStar V s) = tStar V (-s - finrank ℝ V) :=
  fourier_tStar s

/-- **[BDKDE06, §3 (iv)], p. 5**: `F[U*_λ] = −iU*_{−λ−m}`; `F` maps `𝒰` onto `−i𝒰` (§5, p. 9). -/
theorem section_3_iv_fourier_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    𝓕 (uStar V v s) = (-Complex.I) • uStar V v (-s - finrank ℝ V) :=
  fourier_uStar v s

/-! ### §4: convolution of `T*_λ` and `U*_λ`, pp. 5–9 -/

/-- **[BDKDE06, §4], p. 6**: for `Re α > 0`, Riesz's kernel is the locally integrable function
`R_α = Γ((m − α)/2)/(2^απ^{m/2}Γ(α/2)) |x|^{α−m}`; it is `Γ((m − α)/2)/(2^απ^{(α+m)/2}) T*_{α−m}` by
definition (`rieszKernel`). -/
theorem section_4_riesz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {γ : ℂ} (hγ : 0 < γ.re) :
    IsFunctionDist (rieszKernel V γ) (fun x => Complex.Gamma ((finrank ℝ V - γ) / 2) *
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma (γ / 2))⁻¹ *
        (‖x‖ : ℂ) ^ (γ - finrank ℝ V)) :=
  isFunctionDist_rieszKernel hγ

/-- **[BDKDE06, §§4, 8], pp. 6, 16**: Riesz's `R_α = Γ((m − α)/2)/(2^απ^{(α+m)/2}) T*_{α−m}` is
`rieszStar` of [BDeS04b] at real `α`. -/
theorem section_4_riesz_real {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (γ : ℝ) : rieszKernel V γ = rieszStar (V := V) γ :=
  rieszKernel_ofReal γ

/-- **[BDKDE06, §4], p. 6**: `R_{−2l} = (−Δ)ˡδ = 2^{2l}Γ(m/2 + l)/π^{m/2−l} T*_{−m−2l}`:
`⟨R_{−2l}, φ⟩ = ((−Δ)ˡφ)(0)`. -/
theorem section_4_riesz_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (φ : 𝓢(V, ℂ)) :
    rieszStar (V := V) (-(2 * l : ℝ)) φ = (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0 :=
  rieszStar_neg_two_mul l φ

/-- **[BDKDE06, §4], p. 6**: Riesz's convolution formula `R_α ∗ R_β = R_{α+β}`, a genuine
convolution for `Re α, Re β, Re (α + β) < m`. -/
theorem section_4_riesz_convolution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {a b : ℂ} (ha : a.re < finrank ℝ V) (hb : b.re < finrank ℝ V)
    (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolution (rieszKernel V a) (rieszKernel V b) (rieszKernel V (a + b)) :=
  isTemperedConvolution_rieszKernel ha hb hab

/-- **[BDKDE06, Proposition 4.1], p. 6**: `T*_α ∗ T*_β = c_m(α, β) T*_{α+β+m}`, `c_m(α, β) =
π^{m/2}Γ(−(α + β + m)/2)/(Γ(−α/2)Γ(−β/2))`, a genuine convolution for `(α, β) ∈ Ω` (where finite: `α
+ β + m ∉ 2ℕ`). -/
theorem proposition_4_1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (α, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β) (convConst V α β • tStar V (α + β + finrank ℝ V)) :=
  isTemperedConvolution_tStar_tStar_of_mem h hdef

/-- **[BDKDE06, Proposition 4.1], comment A, p. 7**: on `Φ_m` (in fact on `Re α < 0`, `Re β < 0`,
`Re (α + β) < −m`, which contains `Φ_m` and, comment B, `Ψ₃ ∖ S_m`, `Ψ₄ ∖ S_m`) the convolution is
genuine. -/
theorem proposition_4_1_comment_A {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (hα : α.re < 0) (hβ : β.re < 0)
    (hαβ : (α + β).re < -(finrank ℝ V : ℝ)) :
    IsTemperedConvolution (tStar V α) (tStar V β) (convConst V α β • tStar V (α + β + finrank ℝ V)) :=
  isTemperedConvolution_tStar_tStar hα hβ hαβ

/-- **[BDKDE06, Proposition 4.1], comment A, p. 7**: for `Re s > −m`, `T*_s` is the locally
integrable function `π^{(s+m)/2}/Γ((s+m)/2) |x|^s`; on `Φ_m` this applies to `T*_α`, `T*_β`,
`T*_{α+β+m}`. -/
theorem proposition_4_1_comment_A_functions {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re) :
    IsFunctionDist (tStar V s) (fun x => radialNormalizer V s * (‖x‖ : ℂ) ^ s) :=
  isFunctionDist_tStar h

/-- **[BDKDE06, Proposition 4.1], comment C, p. 7**: for every `β` and `k`, `T*_{−m−2k} ∗ T*_β =
c_m(−m − 2k, β) T*_{β−2k}`, a genuine convolution, `c_m(−m − 2k, β) = π^{m/2}∏_{j<k}(j − β/2)/Γ(m/2
+ k)`. -/
theorem proposition_4_1_comment_C {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (k : ℕ) (β : ℂ) :
    IsTemperedConvolution (tStar V (-(finrank ℝ V : ℂ) - 2 * k)) (tStar V β)
      (pochConst V (-β / 2) k • tStar V (β - 2 * k)) :=
  isTemperedConvolution_tStar_neg_sub_two_mul k β

/-- **[BDKDE06, Proposition 4.1], comment C, p. 7**: the constant is `c_m(−m − 2k, β)` where the
Gamma quotient is finite. -/
theorem proposition_4_1_comment_C_const {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (k : ℕ) (β : ℂ) (h : ∀ n : ℕ, β - 2 * k ≠ 2 * n) :
    convConst V (-(finrank ℝ V : ℂ) - 2 * k) β = pochConst V (-β / 2) k :=
  convConst_neg_finrank_sub_two_mul k β h

/-- **[BDKDE06, Proposition 4.1], comment C, p. 7**: the same with the roles of `α`, `β`
exchanged. -/
theorem proposition_4_1_comment_C_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (α : ℂ) (l : ℕ) :
    IsTemperedConvolution (tStar V α) (tStar V (-(finrank ℝ V : ℂ) - 2 * l))
      (pochConst V (-α / 2) l • tStar V (α - 2 * l)) :=
  (isTemperedConvolution_tStar_neg_sub_two_mul l α).symm

/-- **[BDKDE06, Proposition 4.1], comment D, p. 7**: on `Ω` the genuine convolution is the `∗`
operation `ttConv` defined off `Ω` by continuation, `c_m(α, β) T*_{α+β+m}` (where finite). -/
theorem proposition_4_1_comment_D {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (α, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β) (ttConv V α β) :=
  isTemperedConvolution_tStar_tStar_ttConv h hdef

/-- **[BDKDE06, Proposition 4.2 (i)], p. 7**: for `(α + 1, β) ∈ Ω`, `U*_α ∗ T*_β = T*_β ∗ U*_α =
c_m(α − 1, β) U*_{α+β+m}`, genuine convolutions (where finite). -/
theorem proposition_4_2_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (α + 1, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedConvolution (uStar V v α) (tStar V β)
        (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) ∧
      IsTemperedConvolution (tStar V β) (uStar V v α)
        (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) :=
  isTemperedConvolution_uStar_tStar_of_mem v h hdef

/-- **[BDKDE06, Proposition 4.2 (ii)], p. 7**: for `(α + 1, β + 1) ∈ Ω`, `U*_α ∗ U*_β = −2π/(α + β +
m) c_m(α − 1, β − 1) T*_{α+β+m}`, the scalar part `−∑ᵢ U*_{α,bᵢ} ∗ U*_{β,bᵢ}`, genuine (where
finite). -/
theorem proposition_4_2_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {α β : ℂ}
    (h : (α + 1, β + 1) ∈ convOmegaSet (finrank ℝ V)) (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      ((-convConstUU V α β) • tStar V (α + β + finrank ℝ V)) :=
  isTemperedConvolutionSum_uStar_uStar_of_mem b h hdef

/-- **[BDKDE06, Proposition 4.2 (ii)], p. 7**: the bivector part vanishes, `⟨U*_α⟩_u ∗ ⟨U*_β⟩_v =
⟨U*_α⟩_v ∗ ⟨U*_β⟩_u`. -/
theorem proposition_4_2_ii_bivector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) {α β : ℂ} (h : (α + 1, β + 1) ∈ convOmegaSet (finrank ℝ V)) :
    ∃ W, IsTemperedConvolution (uStar V u α) (uStar V v β) W ∧
      IsTemperedConvolution (uStar V v α) (uStar V u β) W :=
  exists_isTemperedConvolution_uStar_uStar_comm_of_mem u v h

/-- **[BDKDE06, (4.5)], p. 8**: `∂(T*_{α+1} ∗ T*_β) = (α + 1)c_m(α − 1, β)U*_{α+β+m}`, in the
direction `v`, with the convolutions of Definition 4.3. -/
theorem section_4_display_4_5 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : α + 1 + β + finrank ℝ V ≠ 0) :
    ∂_{v} (ttConv V (α + 1) β) = (α + 1) • utConv V v (α + 1 - 1) β :=
  (lineDerivOp_ttConv v h).1

/-- **[BDKDE06, Definition 4.3 (ii)], p. 8**: its constant is that of Proposition 4.2 (ii), `−2π/(α
+ β + m) c_m(α − 1, β − 1) = π^{m/2+1}Γ(−(α + β + m)/2)/(Γ((1 − α)/2)Γ((1 − β)/2))`. -/
theorem definition_4_3_ii_const {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α β : ℂ) (h : α + β + finrank ℝ V ≠ 0) :
    convConstUU V α β = -2 * π / (α + β + finrank ℝ V) * convConst V (α - 1) (β - 1) :=
  convConstUU_eq α β h

/-- **[BDKDE06, Remark 4.4 (i)], p. 8**: `I^λ[I^μ[f]] = I^{λ+μ}[f]`, a genuine convolution of the
kernels for `Re λ, Re μ, Re (λ + μ) < m`. -/
theorem remark_4_4_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {a b : ℂ} (ha : a.re < finrank ℝ V) (hb : b.re < finrank ℝ V)
    (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolution (rieszKernel V a) (rieszKernel V b) (rieszKernel V (a + b)) :=
  isTemperedConvolution_rieszKernel ha hb hab

/-- **[BDKDE06, Remark 4.4 (ii)], p. 8**: `J^λ[I^μ[f]] = I^μ[J^λ[f]] = J^{λ+μ}[f]`, a genuine
convolution for `Re λ, Re μ, Re (λ + μ) < m`. -/
theorem remark_4_4_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {a b : ℂ} (ha : a.re < finrank ℝ V) (hb : b.re < finrank ℝ V)
    (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolution (rieszKernelJ V v a) (rieszKernel V b) (rieszKernelJ V v (a + b)) :=
  isTemperedConvolution_rieszKernelJ_rieszKernel v ha hb hab

/-- **[BDKDE06, Remark 4.4 (iii)], p. 8**: `J^λ[J^μ[f]] = I^{λ+μ}[f]`, the scalar part `−∑ᵢ J_{λ,i}
∗ J_{μ,i} = R_{λ+μ}`, genuine for `Re λ, Re μ, Re (λ + μ) < m`. -/
theorem remark_4_4_iii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) {a b : ℂ} (ha : a.re < finrank ℝ V)
    (hb : b.re < finrank ℝ V) (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolutionSum (fun i => rieszKernelJ V (e i) a) (fun i => rieszKernelJ V (e i) b)
      (-rieszKernel V (a + b)) :=
  isTemperedConvolutionSum_rieszKernelJ e ha hb hab

/-- **[BDKDE06, Corollary 4.5 (i)], p. 8**: `T*_α ∗ T*_β = T*_β ∗ T*_α`. -/
theorem corollary_4_5_i_tt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (α β : ℂ) : ttConv V α β = ttConv V β α :=
  ttConv_comm α β

/-- **[BDKDE06, Corollary 4.5 (i)], p. 8**: `U*_α ∗ U*_β = U*_β ∗ U*_α`. -/
theorem corollary_4_5_i_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (α β : ℂ) : uuConv V α β = uuConv V β α :=
  uuConv_comm α β

/-- **[BDKDE06, Corollary 4.5 (i)], p. 8**: a genuine convolution is commutative. -/
theorem corollary_4_5_i_genuine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S T W : 𝓢'(V, ℂ)} (h : IsTemperedConvolution S T W) : IsTemperedConvolution T S W :=
  h.symm

/-- **[BDKDE06, Corollary 4.5 (ii)], pp. 8–9**: for a genuine convolution, `∂(X₁ ∗ X₂) = (∂X₁) ∗ X₂
= X₁ ∗ (∂X₂)`, in the direction `v`. -/
theorem corollary_4_5_ii_genuine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S T W : 𝓢'(V, ℂ)} (h : IsTemperedConvolution S T W) (v : V) :
    IsTemperedConvolution (∂_{v} S) T (∂_{v} W) ∧ IsTemperedConvolution S (∂_{v} T) (∂_{v} W) :=
  ⟨h.lineDerivOp_left v, h.lineDerivOp_right v⟩

/-- **[BDKDE06, Corollary 4.5 (ii)], pp. 8–9**: `∂(T*_α ∗ T*_β) = (∂T*_α) ∗ T*_β = T*_α ∗ (∂T*_β)`
for the convolution of Definition 4.3, `α + β + m ≠ 0`. -/
theorem corollary_4_5_ii_tt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : α + β + finrank ℝ V ≠ 0) :
    ∂_{v} (ttConv V α β) = α • utConv V v (α - 1) β ∧
      ∂_{v} (ttConv V α β) = β • utConv V v (β - 1) α :=
  lineDerivOp_ttConv v h

/-- **[BDKDE06, Corollary 4.5 (ii)], pp. 8–9**: `∂(U*_α ∗ T*_β) = (∂U*_α) ∗ T*_β = U*_α ∗ (∂T*_β)`,
the scalar part. -/
theorem corollary_4_5_ii_ut {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (α β : ℂ) :
    ∑ i, ∂_{b i} (utConv V (b i) α β) = (2 * π : ℂ) • ttConv V (α - 1) β ∧
      ∑ i, ∂_{b i} (utConv V (b i) α β) = (-β) • uuConv V α (β - 1) :=
  sum_lineDerivOp_utConv b α β

/-- **[BDKDE06, Corollary 4.5 (ii)], pp. 8–9**: the bivector part of `∂(U*_α ∗ T*_β)` vanishes. -/
theorem corollary_4_5_ii_ut_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (α β : ℂ) : ∂_{u} (utConv V v α β) = ∂_{v} (utConv V u α β) :=
  lineDerivOp_utConv_comm u v α β

/-- **[BDKDE06, Corollary 4.5 (ii)], pp. 8–9**: `∂(U*_α ∗ U*_β) = (∂U*_α) ∗ U*_β = U*_α ∗ (∂U*_β)`,
`α + β + m ≠ 0`. -/
theorem corollary_4_5_ii_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : α + β + finrank ℝ V ≠ 0) :
    ∂_{v} (uuConv V α β) = (-2 * π : ℂ) • utConv V v β (α - 1) ∧
      ∂_{v} (uuConv V α β) = (-2 * π : ℂ) • utConv V v α (β - 1) :=
  lineDerivOp_uuConv v h

/-! ### §5: products of `T*_λ` and `U*_λ`, pp. 9–10 -/

/-- **[BDKDE06, Proposition 5.1], p. 9**: for `(−α − m, −β − m) ∈ Ω`, `T*_α · T*_β` is a genuine
product, `T*_α · T*_β = c_m(−α − m, −β − m) T*_{α+β}` (where finite). -/
theorem proposition_5_1_tt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (-α - finrank ℝ V, -β - finrank ℝ V) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n) :
    IsTemperedProduct (tStar V α) (tStar V β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) :=
  isTemperedProduct_tStar_tStar_of_mem h hdef

/-- **[BDKDE06, Proposition 5.1], p. 9**: `T*_α · U*_β = c_m(−α − m, −β − m − 1) U*_{α+β}`, genuine
under the hypothesis the proof gives, `(−β − m + 1, −α − m) ∈ Ω`. -/
theorem proposition_5_1_tu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (-β - finrank ℝ V + 1, -α - finrank ℝ V) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedProduct (tStar V α) (uStar V v β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V - 1) • uStar V v (α + β)) :=
  isTemperedProduct_tStar_uStar_of_mem v h hdef

/-- **[BDKDE06, Proposition 5.1], p. 9**: `U*_α · T*_β = c_m(−α − m − 1, −β − m) U*_{α+β}`. -/
theorem proposition_5_1_ut {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (-α - finrank ℝ V + 1, -β - finrank ℝ V) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedProduct (uStar V v α) (tStar V β)
      (convConst V (-α - finrank ℝ V - 1) (-β - finrank ℝ V) • uStar V v (β + α)) :=
  by rw [convConst_comm]; exact (isTemperedProduct_tStar_uStar_of_mem v h fun n hn =>
    hdef n (by linear_combination hn)).symm

/-- **[BDKDE06, Proposition 5.1], p. 9, and (5.12), p. 10**: `U*_α · U*_β = −2π/(α + β + m) c_m(−α −
m − 1, −β − m − 1) T*_{α+β} = −π^{m/2+1}Γ((α + β + m)/2)/(Γ((α + m + 1)/2)Γ((β + m + 1)/2))
T*_{α+β}`: the scalar part `∑ᵢ U*_{α,bᵢ} · U*_{β,bᵢ}` is minus it. -/
theorem proposition_5_1_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {α β : ℂ}
    (h : (-α - finrank ℝ V + 1, -β - finrank ℝ V + 1) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n) :
    IsTemperedProductSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      (convConstUU V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) :=
  isTemperedProductSum_uStar_uStar_of_mem b h hdef

/-- **[BDKDE06, Proposition 5.1], p. 9**: the products of the functions `T*_α`, `T*_β` (`Re α, Re β,
Re (α + β) > −m`). -/
theorem proposition_5_1_functions {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (hα : -(finrank ℝ V : ℝ) < α.re)
    (hβ : -(finrank ℝ V : ℝ) < β.re) (hαβ : -(finrank ℝ V : ℝ) < (α + β).re) :
    IsTemperedProduct (tStar V α) (tStar V β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) :=
  isTemperedProduct_tStar_tStar hα hβ hαβ

/-- **[BDKDE06, §5], p. 10**: `F[T*_{−α−m} ∗ T*_{−β−m}] = c_m(−α − m, −β − m) T*_{α+β}` for the
convolution of Definition 4.3, every `α`, `β`. -/
theorem section_5_fourier_defined {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (α β : ℂ) :
    𝓕 (ttConv V (-α - finrank ℝ V) (-β - finrank ℝ V)) =
      convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β) :=
  fourier_ttConv α β

/-- **[BDKDE06, Remark 5.3], p. 10**: the product is commutative. -/
theorem remark_5_3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {P Q R : 𝓢'(V, ℂ)} (h : IsTemperedProduct P Q R) : IsTemperedProduct Q P R :=
  h.symm

/-! ### §6: mutual relations between `T*_λ` and `U*_λ`, pp. 11–12 -/

/-- **[BDKDE06, §6], p. 11**: `T_λ U_0 = U_0 T_λ = U_λ`, i.e. `T*_λ · U*_0 = c_m(−λ − m, −m − 1)
U*_λ`, a genuine product for `Re λ > −m`. -/
theorem section_6_t_u0 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : -(finrank ℝ V : ℝ) < s.re) :
    IsTemperedProduct (tStar V s) (uStar V v 0)
      (convConst V (-s - finrank ℝ V) (-0 - finrank ℝ V - 1) • uStar V v (s + 0)) :=
  isTemperedProduct_tStar_uStar v hs (by simpa using Module.finrank_pos) (by simpa using hs)

/-- **[BDKDE06, §6], p. 11**: `F[U_0] = F[ω] = −iΓ((m + 1)/2)/π^{(m+1)/2} U_{−m}` (`U*_{−m} =
U_{−m}`), in the direction `v`. -/
theorem section_6_fourier_u0 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (φ : 𝓢(V, ℂ)) :
    ∫ x, ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * 𝓕 φ x =
      -Complex.I * ((Real.Gamma ((finrank ℝ V + 1) / 2) /
        Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) * uStar V v (-(finrank ℝ V : ℂ)) φ :=
  integral_inner_div_norm_mul_fourier v φ

/-- **[BDKDE06, §6], p. 11**: `F[U_0] = (2i/a_{m+1}) Pv ω̄/r^m`, on a real test function in
coordinates: `U*_{−m} = U_{−m}`, the principal value of `ω/r^m`. -/
theorem section_6_fourier_u0_pv {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    ∫ x, ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖x‖ : ℝ) : ℂ) * 𝓕 (testSchwartz hφ hcs) x =
      -Complex.I * ((Real.Gamma ((m + 1) / 2) / Real.pi ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
        (radialFinitePartCoord m j (-(m : ℝ)) φ : ℂ) ∧
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) :=
  integral_coord_div_norm_mul_fourier_testSchwartz hm hφ hcs j

/-- **[BDKDE06, §6], p. 11**: `𝓗 = J⁰`: the kernel `rieszKernelJ` of `J^γ` at `γ = 0` is the Hilbert
kernel `𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`, in the direction `v`. -/
theorem section_6_hilbert_J0 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) : rieszKernelJ V v 0 = hilbertKernelStar V v :=
  rieszKernelJ_zero v

/-- **[BDKDE06, §6 (ii)], p. 11**: `𝓗[T*_λ] = −(1/√π)Γ((1 − λ)/2)/Γ(−λ/2) U*_λ`, a genuine
convolution for `Re λ < 0`. -/
theorem section_6_hilbert_t {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertKernelStar V v) (tStar V s)
      ((-(((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹)) •
        uStar V v s) :=
  isTemperedConvolution_hilbertKernelStar_tStar v hs

/-- **[BDKDE06, §6 (ii)], p. 11**: `𝓗[T*_λ] = −(1/√π)Γ((1 − λ)/2)/Γ(−λ/2) U*_λ`, continued to every
`λ` with the convolution `U*_{−m} ∗ T*_λ` of Definition 4.3 (defined for `λ ∉ ℕ`), in the
direction `v`. -/
theorem section_6_hilbert_t_continued {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) (s : ℂ) :
    (-hilbertConst V) • utConv V v (-finrank ℝ V) s =
      (-(((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹)) •
        uStar V v s :=
  neg_hilbertConst_smul_utConv v s

/-- **[BDKDE06, §6 (ii)], p. 11**: `𝓗[U*_λ] = −√πΓ(−λ/2)/Γ((1 − λ)/2) T*_λ`, the scalar part `−∑ᵢ 𝓗ᵢ
∗ U*ᵢ`, genuine for `Re λ < 0`. -/
theorem section_6_hilbert_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) (fun i => uStar V (b i) s)
      (((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹) •
        tStar V s) :=
  isTemperedConvolutionSum_hilbertKernelStar_uStar b hs

/-- **[BDKDE06, §6 (ii)], p. 11**: `𝓗[U*_λ] = −√πΓ(−λ/2)/Γ((1 − λ)/2) T*_λ`, continued to every
`λ` with the convolution `U*_{−m} ∗ U*_λ` of Definition 4.3 (defined for `λ ∉ ℕ`). -/
theorem section_6_hilbert_u_continued {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (s : ℂ) :
    (-hilbertConst V) • uuConv V (-finrank ℝ V) s =
      (-((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹)) •
        tStar V s :=
  neg_hilbertConst_smul_uuConv s

/-- **[BDKDE06, §6 (i)], p. 11**: `∂δ ∗ T*_λ = λU*_{λ−1}`, as `U*_{−m−1} ∗ T*_λ =
π^{m/2}(−λ/2)/Γ(m/2 + 1) U*_{λ−1}` with `∂δ = −2Γ(m/2 + 1)/π^{m/2} U*_{−m−1}`, genuine for every
`λ`. -/
theorem section_6_i_dirac_delta {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    IsTemperedConvolution (uStar V v (-(finrank ℝ V : ℂ) - 2 * (0 : ℕ) - 1)) (tStar V s)
      (pochConst V (-s / 2) (0 + 1) • uStar V v (s - 2 * (0 : ℕ) - 1)) :=
  isTemperedConvolution_uStar_neg_sub_two_mul_sub_one v 0 s

/-- **[BDKDE06, §6 (iv)], p. 11**: `𝓗∂[T*_λ] = 2√πΓ((1 − λ)/2)/Γ(−λ/2) T*_{λ−1}`, genuine for `Re λ
< 0`. -/
theorem section_6_iv_hilbert_dirac_t {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertDiracKernelStar V) (tStar V s)
      ((2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹) •
        tStar V (s - 1)) :=
  isTemperedConvolution_hilbertDiracKernelStar_tStar hs

/-- **[BDKDE06, §6 (iv)], p. 11**: `𝓗∂[T*_λ] = 2√πΓ((1 − λ)/2)/Γ(−λ/2) T*_{λ−1}` for every `λ`,
with the convolution of Definition 4.3 and `𝓗∂ = 2πΓ((m + 1)/2)/π^{(m+1)/2} T*_{−m−1}`. -/
theorem section_6_iv_hilbert_dirac_t_continued {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (s : ℂ) :
    (2 * π * hilbertConst V) • ttConv V (-1 - finrank ℝ V) s =
      (2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹) •
        tStar V (s - 1) :=
  hilbertDirac_smul_ttConv s

/-- **[BDKDE06, §6 (iv)], p. 11**: `𝓗∂[U*_λ] = 2√πΓ(1 − λ/2)/Γ((1 − λ)/2) U*_{λ−1}`, genuine for `Re
λ < 0`. -/
theorem section_6_iv_hilbert_dirac_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertDiracKernelStar V) (uStar V v s)
      ((2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (1 - s / 2) *
        (Complex.Gamma ((1 - s) / 2))⁻¹) • uStar V v (s - 1)) :=
  isTemperedConvolution_hilbertDiracKernelStar_uStar v hs

/-- **[BDKDE06, §6 (iv)], p. 11**: `𝓗∂[U*_λ] = 2√πΓ(1 − λ/2)/Γ((1 − λ)/2) U*_{λ−1}` for every `λ`,
with the convolution of Definition 4.3, in the direction `v`. -/
theorem section_6_iv_hilbert_dirac_u_continued {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) (s : ℂ) :
    (2 * π * hilbertConst V) • utConv V v s (-1 - finrank ℝ V) =
      (2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (1 - s / 2) *
        (Complex.Gamma ((1 - s) / 2))⁻¹) • uStar V v (s - 1) :=
  hilbertDirac_smul_utConv v s

/-- **[BDKDE06, §6, the multiplication operators (i)], p. 12**: `ix T*_{−λ−m} = −iλ/(2π)
U*_{−λ−m+1}`. -/
theorem section_6_mult_i_t {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    Complex.I • innerCoordMul V v (tStar V (-s - finrank ℝ V)) =
      (-Complex.I * s / (2 * π)) • uStar V v (-s - finrank ℝ V + 1) :=
  ix_tStar v s

/-- **[BDKDE06, §6, the multiplication operators (i)], p. 12**: `ix U*_{−λ−m} = −iT*_{−λ−m+1}`, the
scalar part. -/
theorem section_6_mult_i_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    -(Complex.I • ∑ i, innerCoordMul V (b i) (uStar V (b i) (-s - finrank ℝ V))) =
      (-Complex.I) • tStar V (-s - finrank ℝ V + 1) :=
  ix_uStar b s

/-- **[BDKDE06, §6, the multiplication operators (ii)], p. 12**: `iω T*_{−λ−m} = i(1/√π)Γ((1 −
λ)/2)/Γ(−λ/2) U*_{−λ−m}` (printed `−iλ/(2π)`, `section_6_mult_ii_t_printed`), a genuine product for
`Re λ < 0`. -/
theorem section_6_mult_ii_t {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (iomegaStar V v) (tStar V (-s - finrank ℝ V))
      ((Complex.I * (((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) *
        (Complex.Gamma (-s / 2))⁻¹)) • uStar V v (-s - finrank ℝ V)) :=
  isTemperedProduct_iomegaStar_tStar v hs

/-- **[BDKDE06, §6, the multiplication operators (ii)], p. 12**: `iω U*_{−λ−m} = −i√πΓ(−λ/2)/Γ((1 −
λ)/2) T*_{−λ−m}` (printed `−iT*_{−λ−m}`, `section_6_mult_ii_u_printed`): `∑ᵢ (iω)ᵢ U*ᵢ` is minus it,
a genuine product for `Re λ < 0`. -/
theorem section_6_mult_ii_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProductSum (fun i => iomegaStar V (b i)) (fun i => uStar V (b i) (-s - finrank ℝ V))
      ((Complex.I * ((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) *
        (Complex.Gamma ((1 - s) / 2))⁻¹)) • tStar V (-s - finrank ℝ V)) :=
  isTemperedProductSum_iomegaStar_uStar b hs

/-- **[BDKDE06, §6, the multiplication operators (iii)], p. 12**: `r² T*_{−λ−m} = −λ/(2π)
T*_{−λ−m+2}`. -/
theorem section_6_mult_iii_t {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC 1) (tStar V (-s - finrank ℝ V)) =
      (-s / (2 * π)) • tStar V (-s - finrank ℝ V + 2) :=
  rSq_tStar s

/-- **[BDKDE06, §6, the multiplication operators (iii)], p. 12**: `r² U*_{−λ−m} = (1 − λ)/(2π)
U*_{−λ−m+2}`. -/
theorem section_6_mult_iii_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC 1) (uStar V v (-s - finrank ℝ V)) =
      ((1 - s) / (2 * π)) • uStar V v (-s - finrank ℝ V + 2) :=
  rSq_uStar v s

/-- **[BDKDE06, §6, the multiplication operators (iv)], p. 12**: `r T*_{−λ−m} = (1/√π)Γ((1 −
λ)/2)/Γ(−λ/2) T*_{−λ−m+1}` (printed `−λ/(2π)`, `section_6_mult_iv_t_printed`), a genuine product for
`Re λ < 0`. -/
theorem section_6_mult_iv_t {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (rStar V) (tStar V (-s - finrank ℝ V))
      ((((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹) •
        tStar V (-s - finrank ℝ V + 1)) :=
  isTemperedProduct_rStar_tStar hs

/-- **[BDKDE06, §6, the multiplication operators (iv)], p. 12**: `r U*_{−λ−m} = (1/√π)Γ(1 −
λ/2)/Γ((1 − λ)/2) U*_{−λ−m+1}` (printed `(1 − λ)/(2π)`, `section_6_mult_iv_u_printed`), a genuine
product for `Re λ < 0`. -/
theorem section_6_mult_iv_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (rStar V) (uStar V v (-s - finrank ℝ V))
      ((((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma (1 - s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹) •
        uStar V v (-s - finrank ℝ V + 1)) :=
  isTemperedProduct_rStar_uStar v hs

/-- **[BDKDE06, §6, the operators in the families (i)], p. 12**: `∂δ = −2Γ(m/2 + 1)/π^{m/2}
U*_{−m−1}`, in the direction `v`. -/
theorem section_6_ops_i_dirac_delta {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) :
    ∂_{v} (TemperedDistribution.delta (0 : V)) =
      ((-(2 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2)) : ℝ) : ℂ) •
        uStar V v (-(finrank ℝ V : ℂ) - 1) :=
  lineDerivOp_delta_eq_uStar v

/-- **[BDKDE06, §6, the operators in the families (i)], p. 12**: `ix = iΓ(m/2 + 1)/π^{m/2+1} U*_1`,
in the direction `v`. -/
theorem section_6_ops_i_ix {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) :
    IsFunctionDist ((Complex.I * Complex.Gamma (finrank ℝ V / 2 + 1) *
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1))⁻¹) • uStar V v 1)
      (fun x => Complex.I * ((⟪x, v⟫_ℝ : ℝ) : ℂ)) :=
  isFunctionDist_ix v

/-- **[BDKDE06, §6, the operators in the families (ii)], p. 12**: `𝓗 = (2/a_{m+1}) Pv ω̄/r^m = −Γ((m
+ 1)/2)/π^{(m+1)/2} U*_{−m}`, in coordinates, `⟨Pv ω̄/r^m, φ⟩ⱼ = −⟨U_{−m}, φ⟩ⱼ`. -/
theorem section_6_ops_ii_hilbert {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ)) φ =
      -(Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
        normalizedRadialUCoord m j (-(m : ℝ)) φ :=
  hilbertKernel_eq_normalizedRadialUCoord j φ

/-- **[BDKDE06, §6, the operators in the families (ii)], p. 12**: `iω = iΓ((m + 1)/2)/π^{(m+1)/2}
U*_0`, in the direction `v`. -/
theorem section_6_ops_ii_iomega {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) :
    IsFunctionDist (iomegaStar V v) (fun x => Complex.I * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ)) :=
  isFunctionDist_iomegaStar v

/-- **[BDKDE06, §6, the operators in the families (iii)], p. 12**: `Δδ = −4Γ(m/2 + 1)/π^{m/2−1}
T*_{−m−2}` (printed with `+`, `section_6_ops_iii_laplace_delta_printed`). -/
theorem section_6_ops_iii_laplace_delta {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    Δ (TemperedDistribution.delta (0 : V)) =
      ((-(4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) : ℂ) •
        tStar V (-(finrank ℝ V : ℂ) - 2) :=
  laplacian_delta_eq_tStar

/-- **[BDKDE06, §6, the operators in the families (iii)], p. 12**: `r² = Γ(m/2 + 1)/π^{m/2+1}
T*_2`. -/
theorem section_6_ops_iii_rsq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    IsFunctionDist ((Complex.Gamma (finrank ℝ V / 2 + 1) *
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1))⁻¹) • tStar V 2) (fun x => ((‖x‖ ^ 2 : ℝ) : ℂ)) :=
  isFunctionDist_rSq

/-- **[BDKDE06, §6, the operators in the families (iv)], p. 12**: `𝓗∂ = ∂𝓗 =
2Γ((m + 1)/2)/π^{(m−1)/2} T*_{−m−1}`: the scalar part `−∑ᵢ ∂ᵢ𝓗ᵢ` of `∂𝓗` is the kernel
`hilbertDiracKernelStar` of the Hilbert–Dirac operator, which is that multiple of `T*_{−m−1}`. -/
theorem section_6_ops_iv_hilbert_dirac {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    -∑ i, ∂_{b i} (hilbertKernelStar V (b i)) = hilbertDiracKernelStar V ∧
      hilbertDiracKernelStar V = (2 * Complex.Gamma ((finrank ℝ V + 1) / 2) *
        ((π : ℂ) ^ (((finrank ℝ V : ℂ) - 1) / 2))⁻¹) • tStar V (-(finrank ℝ V : ℂ) - 1) :=
  neg_sum_lineDerivOp_hilbertKernelStar b

/-- **[BDKDE06, §6, the operators in the families (iv)], p. 12**: the bivector part of `∂𝓗`
vanishes, `∂_u𝓗_v = ∂_v𝓗_u`. -/
theorem section_6_ops_iv_hilbert_dirac_bivector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (u v : V) :
    ∂_{u} (hilbertKernelStar V v) = ∂_{v} (hilbertKernelStar V u) :=
  lineDerivOp_hilbertKernelStar_comm u v

/-- **[BDKDE06, §6, the operators in the families (iv)], p. 12**: `r = Γ((m + 1)/2)/π^{(m+1)/2}
T*_1`. -/
theorem section_6_ops_iv_r {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    : IsFunctionDist (rStar V) (fun x => ((‖x‖ : ℝ) : ℂ)) :=
  isFunctionDist_rStar

/-! ### §7: the fundamental solution of `∂^μ`, pp. 12–16 -/

/-- **[BDKDE06, §7], p. 13**: the scalar part `z⁺_μ a_μ T*_{−m−μ}` of the kernel of `∂^μ` has the
symbol `z⁺_μ(2π|ξ|)^μ`, `Re μ > −m`. -/
theorem section_7_kernel_symbol {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowScalar V μ) f y =
      𝓕⁻ (fun ξ => zPlus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ * 𝓕 f ξ) y :=
  temperedConvolve_diracPowScalar hμ f y

/-- **[BDKDE06, §7], p. 13**: the vector part `−z⁻_μ b_μ U*_{−m−μ}` of the kernel of `∂^μ` has the
symbol `iz⁻_μ(2π|ξ|)^μ ⟨ω, v⟩`. -/
theorem section_7_kernel_symbol_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowVector V v μ) f y =
      𝓕⁻ (fun ξ => Complex.I * zMinus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ *
        ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_diracPowVector v hμ f y

/-- **[BDKDE06, §7.1], p. 13**: `1 ≤ l`, `2l < m`: `∂^{2l}((1/a_m)(1/(2l − 2)) ⋯ (1/4)(1/2)(1/(m −
2)) (1/(m − 4)) ⋯ (1/(m − 2l)) T_{−m+2l}) = δ(x)`, `⟨∂^{2l}T, φ⟩ = ⟨T, (−Δ)ˡφ⟩`. -/
theorem section_7_1_even {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {l : ℕ} (hl : 1 ≤ l)
    (hlm : 2 * l < m) :
    (∏ i ∈ Finset.range (l - 1), (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
        (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1)))) *
        ((-1) ^ l * radialFinitePart m (2 * l - m) (hessianTrace^[l] φ)) =
      φ 0 :=
  prod_mul_radialFinitePart_hessianTrace_iterate hφ hcs hl hlm

/-- **[BDKDE06, §7.1], p. 13**: `2l + 1 < m`: `∂^{2l+1}(−(1/a_m)(1/(2l)) ⋯ (1/4)(1/2)(1/(m − 2)) ⋯
(1/(m − 2l)) U_{−m+2l+1}) = δ(x)`, the scalar part, `⟨∂^{2l+1}U, φ⟩ = ⟨∂U, (−Δ)ˡφ⟩`. -/
theorem section_7_1_odd {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {l : ℕ}
    (hlm : 2 * l + 1 < m) :
    -((∏ i ∈ Finset.range l, (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
          (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1))))) *
        ((-1) ^ l * ∑ j, radialFinitePartCoord m j (2 * l + 1 - m)
          (coordDeriv j (hessianTrace^[l] φ))) =
      φ 0 :=
  prod_mul_sum_radialFinitePartCoord_coordDeriv_hessianTrace_iterate hφ hcs hlm

/-- **[BDKDE06, (7.13)], p. 13**: `E_{2l} = Γ(m/2 − l)/(2^{2l}π^{m/2+l}) T*_{−m+2l}`, `2l < m`:
`∂^{2l}E_{2l} = (−Δ)ˡE_{2l} = δ`. -/
theorem section_7_1_E_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (hl : 2 * l < finrank ℝ V) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l]
        ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
            tStar V (-(finrank ℝ V : ℂ) + 2 * l)) = TemperedDistribution.delta (0 : V) :=
  fundamental_even l hl

/-- **[BDKDE06, (7.14)], p. 13**: `E_{2l+1} = −Γ(m/2 − l)/(2^{2l+1}π^{m/2+l+1}) U*_{−m+2l+1}`, `2l +
1 < m`: `∂^{2l+1}E_{2l+1} = δ`, the scalar part, the bivector part vanishing. -/
theorem section_7_1_E_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (l : ℕ)
    (hl : 2 * l + 1 < finrank ℝ V) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i}
        ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
            uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1))) =
        TemperedDistribution.delta (0 : V) ∧
      ∀ u v : V, ∂_{u} (uStar V v (-(finrank ℝ V : ℂ) + 2 * l + 1)) =
        ∂_{v} (uStar V u (-(finrank ℝ V : ℂ) + 2 * l + 1)) :=
  fundamental_odd b l hl

/-- **[BDKDE06, §7.2], p. 13**: odd `m`, `T*_{−2m−2k−1} ∗ T*_{2k+1} = π^m/(Γ(m + k + 1/2)Γ(−k −
1/2)) δ`, genuine. -/
theorem section_7_2_tt_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    IsTemperedConvolution (tStar V (-2 * finrank ℝ V - 2 * k - 1)) (tStar V (2 * k + 1))
      (((π : ℂ) ^ (finrank ℝ V : ℂ) * (Complex.Gamma (finrank ℝ V + k + 1 / 2))⁻¹ *
        (Complex.Gamma (-k - 1 / 2))⁻¹) • TemperedDistribution.delta (0 : V)) :=
  isTemperedConvolution_tStar_odd_dim hm k

/-- **[BDKDE06, §7.2], p. 13**: odd `m`, `U*_{−2m−2k} ∗ U*_{2k} = π^{m+1}/(Γ(m + k + 1/2)Γ(−k +
1/2)) δ`, the scalar part, genuine. -/
theorem section_7_2_uu_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) (-2 * finrank ℝ V - 2 * k))
      (fun i => uStar V (b i) (2 * k))
      ((-((π : ℂ) ^ ((finrank ℝ V : ℂ) + 1) * (Complex.Gamma (finrank ℝ V + k + 1 / 2))⁻¹ *
        (Complex.Gamma (-k + 1 / 2))⁻¹)) • TemperedDistribution.delta (0 : V)) :=
  isTemperedConvolutionSum_uStar_odd_dim b hm k

/-- **[BDKDE06, (7.15)], p. 13**: odd `m = 2j + 1`, `E_{m+2k} = −Γ(1/2 − k)/(2^{m+2k}π^{1/2+m+k})
U*_{2k}`: `∂^{m+2k}E_{m+2k} = δ`, the scalar part. -/
theorem section_7_2_E_odd_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[j + k] (-∑ i, ∂_{b i}
        ((-(Complex.Gamma (1 / 2 - k) * ((2 : ℂ) ^ (finrank ℝ V + 2 * k) *
          (π : ℂ) ^ ((1 : ℂ) / 2 + finrank ℝ V + k))⁻¹)) • uStar V (b i) (2 * k))) =
      TemperedDistribution.delta (0 : V) :=
  fundamental_odd_dim_uStar b hm k

/-- **[BDKDE06, (7.16)], p. 13**: odd `m = 2j + 1`, `E_{m+2k+1} = Γ(−1/2 −
k)/(2^{m+2k+1}π^{1/2+m+k}) T*_{2k+1}`: `∂^{m+2k+1}E_{m+2k+1} = δ`. -/
theorem section_7_2_E_odd_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[j + k + 1]
        ((Complex.Gamma (-1 / 2 - k) * ((2 : ℂ) ^ (finrank ℝ V + 2 * k + 1) *
          (π : ℂ) ^ ((1 : ℂ) / 2 + finrank ℝ V + k))⁻¹) • tStar V (2 * k + 1)) =
      TemperedDistribution.delta (0 : V) :=
  fundamental_odd_dim_tStar hm k

/-- **[BDKDE06, §7.2], p. 14**: `∂ ln r = (2/a_m) U*_{−1}`, `a_m = 2π^{m/2}/Γ(m/2)`, in the
direction `v`: `⟨∂_v ln r, ψ⟩ = −∫ ln|x| ∂_vψ = (2/a_m)⟨⟨U*_{−1}⟩_v, ψ⟩`. -/
theorem section_7_2_dirac_log {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (ψ : 𝓢(V, ℂ)) :
    -∫ x, Complex.log ‖x‖ * (∂_{v} ψ) x =
      (2 / (2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) / Complex.Gamma ((finrank ℝ V : ℂ) / 2))) *
        uStar V v (-1) ψ :=
  neg_integral_log_mul_lineDerivOp v ψ

/-- **[BDKDE06, §7.2], p. 14**: even `m = 2(j + 1)`, `E_m = −1/(2^{m−1}π^{m/2}Γ(m/2)) ln r` (printed
without `π^{m/2}`, `section_7_2_E_m_printed`) is a fundamental solution of `∂^m = (−Δ)^{m/2}`:
`⟨E_m, (−Δ)^{m/2}φ⟩ = φ(0)`. -/
theorem section_7_2_E_m {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (φ : 𝓢(V, ℂ)) :
    -1 / (2 ^ (finrank ℝ V - 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
        Complex.Gamma ((finrank ℝ V : ℂ) / 2)) *
      ∫ x, Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1] φ) x = φ 0 :=
  fundamental_even_dim_m hm φ

/-- **[BDKDE06, Proposition 7.1], (7.18), p. 14**: even `m = 2(j + 1)`, `E_{m+2k} = (p_{2k} ln r +
q) T*_{2k}`, `p_{2k} = (−1/(4π))ᵏ p₀/k!` with `p₀ = −1/(2^{m−1}π^m)` (printed `−1/(2^{m−1}Γ(m/2))`,
`proposition_7_1_printed`), is a fundamental solution of `∂^{m+2k} = (−Δ)^{m/2+k}` for every `q`, in
particular for `q_{2k}` of (7.19): `⟨E_{m+2k}, (−Δ)^{m/2+k}φ⟩ = φ(0)`. -/
theorem proposition_7_1_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) (q : ℂ)
    (φ : 𝓢(V, ℂ)) :
    pEven (finrank ℝ V) k * (radialNormalizer V (2 * k) * ∫ x, (‖x‖ : ℂ) ^ (2 * k : ℂ) *
        Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ) x) +
      q * tStar V (2 * k) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ) = φ 0 :=
  fundamental_even_dim_log hm k q φ

/-- **[BDKDE06, Proposition 7.1], (7.17), p. 14**: even `m = 2(j + 1)`, `E_{m+2k+1} = (p_{2k+1} ln r
+ q) U*_{2k+1}`, `p_{2k+1} = 2(−1/(4π))^{k+1}p₀/k!`, is a fundamental solution of `∂^{m+2k+1}` for
every `q`, the scalar part: `∑ᵢ⟨E_{m+2k+1,i}, ∂ᵢ(−Δ)^{m/2+k}φ⟩ = φ(0)`. -/
theorem proposition_7_1_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) (q : ℂ) (φ : 𝓢(V, ℂ)) :
    pOdd (finrank ℝ V) k * (radialNormalizer V (2 * k + 1 + 1) * ∑ i, ∫ x,
        (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ)) x)) +
      q * ∑ i, uStar V (b i) (2 * k + 1) (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ)) =
        φ 0 :=
  fundamental_even_dim_log_odd b hm k q φ

/-- **[BDKDE06, Proposition 7.1], (7.17), p. 14**: the bivector part of `∂E_{m+2k+1}` vanishes,
`∂_uE_v = ∂_vE_u` for `E = (p ln r + q) U*_{2k+1}`, every `p`, `q`. -/
theorem proposition_7_1_odd_bivector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (k : ℕ) (p q : ℂ) (ψ : 𝓢(V, ℂ)) :
    p * (radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) *
        Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{u} ψ) x)) +
      q * uStar V v (2 * k + 1) (∂_{u} ψ) =
    p * (radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) *
        Complex.log ‖x‖ * (((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{v} ψ) x)) +
      q * uStar V u (2 * k + 1) (∂_{v} ψ) :=
  fundamental_even_dim_log_odd_bivector u v k p q ψ

/-- **[BDKDE06, (7.20)], p. 14**: the closed forms (7.19) satisfy `p_{2k} = p_{2k−1}/(2k)`, `q_{2k}
= (q_{2k−1} − p_{2k−1}/(2k))/(2k)`, `k ≥ 1`. -/
theorem proposition_7_1_recurrence_even (m k : ℕ) :
    pEven m (k + 1) = pOdd m k / (2 * (k + 1 : ℕ)) ∧
      qEven m (k + 1) = (qOdd m k - pOdd m k / (2 * (k + 1 : ℕ))) / (2 * (k + 1 : ℕ)) :=
  pEven_qEven_succ m k

/-- **[BDKDE06, (7.21)], p. 15**: the closed forms (7.19) satisfy `p_{2k+1} = −p_{2k}/(2π)`,
`q_{2k+1} = −(q_{2k} − p_{2k}/(m + 2k))/(2π)`. -/
theorem proposition_7_1_recurrence_odd (m k : ℕ) :
    pOdd m k = -(1 / (2 * π)) * pEven m k ∧
      qOdd m k = -(1 / (2 * π)) * (qEven m k - pEven m k / ((m : ℂ) + 2 * k)) :=
  pOdd_qOdd m k

/-- **[BDKDE06, §7.3], p. 15**: `T*_{−m−μ} ∗ T*_{−m+μ} = π^m/(Γ((m + μ)/2)Γ((m − μ)/2)) δ`, with
the convolution of Definition 4.3, for every `μ`. -/
theorem section_7_3_tt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (μ : ℂ) :
    ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) =
      ((π : ℂ) ^ (finrank ℝ V : ℂ) * (Complex.Gamma ((finrank ℝ V + μ) / 2))⁻¹ *
        (Complex.Gamma ((finrank ℝ V - μ) / 2))⁻¹) • TemperedDistribution.delta (0 : V) :=
  ttConv_neg_finrank_sub_add μ

/-- **[BDKDE06, §7.3], p. 15**: `U*_{−m−μ} ∗ U*_{−m+μ} = π^{m+1}/(Γ((m + μ + 1)/2)Γ((m − μ +
1)/2)) δ`, with the convolution of Definition 4.3, for every `μ`. -/
theorem section_7_3_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (μ : ℂ) :
    uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) =
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) + 1) * (Complex.Gamma ((finrank ℝ V + μ + 1) / 2))⁻¹ *
        (Complex.Gamma ((finrank ℝ V - μ + 1) / 2))⁻¹) • TemperedDistribution.delta (0 : V) :=
  uuConv_neg_finrank_sub_add μ

/-- **[BDKDE06, §7.3], p. 15**: the first mixed term, `2^μΓ((m + μ)/2)/π^{(m−μ)/2} T*_{−m−μ} ∗
U*_{−m+μ} = 2^μΓ((m + 1)/2)/(π^{−μ/2}Γ((m − μ + 1)/2)) U*_{−m}` (the common factor
`(1 + e^{iπμ})/2 C_U` dropped), with the convolution of Definition 4.3, in the direction `v`. -/
theorem section_7_3_mixed_tu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {μ : ℂ} (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0) :
    powConstA V μ • utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ) =
      ((2 : ℂ) ^ μ * Complex.Gamma ((finrank ℝ V + 1) / 2) *
        ((π : ℂ) ^ (-μ / 2) * Complex.Gamma ((finrank ℝ V - μ + 1) / 2))⁻¹) •
          uStar V v (-finrank ℝ V) :=
  powConstA_smul_utConv v hA

/-- **[BDKDE06, §7.3], p. 15**: the second mixed term, `2^μΓ((m + μ + 1)/2)/π^{(m−μ+1)/2}
U*_{−m−μ} ∗ T*_{−m+μ} = 2^μΓ((m + 1)/2)/(π^{−(μ−1)/2}Γ((m − μ)/2)) U*_{−m}` (the common factor
`−(1 − e^{iπμ})/2 C_T` dropped), with the convolution of Definition 4.3, in the direction `v`. -/
theorem section_7_3_mixed_ut {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {μ : ℂ} (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0) :
    powConstB V μ • utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ) =
      ((2 : ℂ) ^ μ * Complex.Gamma ((finrank ℝ V + 1) / 2) *
        ((π : ℂ) ^ (-(μ - 1) / 2) * Complex.Gamma ((finrank ℝ V - μ) / 2))⁻¹) •
          uStar V v (-finrank ℝ V) :=
  powConstB_smul_utConv v hB

/-- **[BDKDE06, (7.22)], p. 15**: the condition `C_T/C_U = π^{1/2}(1 + e^{iπμ})/(1 − e^{iπμ}) Γ((m −
μ)/2)/Γ((m − μ + 1)/2)`, cross-multiplied. -/
theorem section_7_3_condition {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : ℂ) :
    fundConstT V μ * (1 - Complex.exp (Complex.I * π * μ)) *
        Complex.Gamma ((finrank ℝ V - μ + 1) / 2) =
      fundConstU V μ * ((π : ℂ) ^ (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * π * μ))) *
        Complex.Gamma ((finrank ℝ V - μ) / 2) :=
  fundConstT_fundConstU_condition μ

/-- **[BDKDE06, §7.3], p. 16**: for `|Re μ| < m`, `∂^μ E_μ = δ`, `E_μ = C_T T*_{−m+μ} + C_U
U*_{−m+μ}`: the scalar part, every convolution genuine. -/
theorem section_7_3_scalar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {μ : ℂ}
    (h1 : -(finrank ℝ V : ℝ) < μ.re) (h2 : μ.re < finrank ℝ V) :
    IsTemperedConvolution (diracPowScalar V μ) (fundConstT V μ • tStar V (-finrank ℝ V + μ))
        ((zPlus μ * powConstA V μ * fundConstT V μ) •
          ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      IsTemperedConvolutionSum (fun i => diracPowVector V (b i) μ)
        (fun i => fundConstU V μ • uStar V (b i) (-finrank ℝ V + μ))
        ((zMinus μ * powConstB V μ * fundConstU V μ) •
          uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      (zPlus μ * powConstA V μ * fundConstT V μ) •
          ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) -
        (zMinus μ * powConstB V μ * fundConstU V μ) •
          uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) = TemperedDistribution.delta (0 : V) :=
  fundamental_complex_scalar b h1 h2

/-- **[BDKDE06, §7.3], p. 15**: for `|Re μ| < m`, the mixed terms of `∂^μ E_μ` are genuine and
cancel. -/
theorem section_7_3_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {μ : ℂ} (h1 : -(finrank ℝ V : ℝ) < μ.re)
    (h2 : μ.re < finrank ℝ V) :
    IsTemperedConvolution (diracPowScalar V μ) (fundConstU V μ • uStar V v (-finrank ℝ V + μ))
        ((zPlus μ * powConstA V μ * fundConstU V μ) •
          utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ)) ∧
      IsTemperedConvolution (diracPowVector V v μ) (fundConstT V μ • tStar V (-finrank ℝ V + μ))
        ((-(zMinus μ * powConstB V μ * fundConstT V μ)) •
          utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      (zPlus μ * powConstA V μ * fundConstU V μ) •
          utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ) +
        (-(zMinus μ * powConstB V μ * fundConstT V μ)) •
          utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ) = 0 :=
  fundamental_complex_vector v h1 h2

/-- **[BDKDE06, §7.3], p. 16, formally**: `∂^μ E_μ = δ` with the convolutions of Definition 4.3, for
every `μ` with `Γ((m ± μ)/2)`, `Γ((m ± μ + 1)/2)` finite (every `μ ∉ ℕ`, `μ ≠ −m − k`), the scalar
part. -/
theorem section_7_3_formal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {μ : ℂ}
    (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0)
    (hA' : Complex.Gamma ((finrank ℝ V - μ) / 2) ≠ 0)
    (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0)
    (hB' : Complex.Gamma ((finrank ℝ V - μ + 1) / 2) ≠ 0) :
    (zPlus μ * powConstA V μ * fundConstT V μ) •
        ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) -
      (zMinus μ * powConstB V μ * fundConstU V μ) •
        uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) = TemperedDistribution.delta (0 : V) :=
  fundamental_complex_formal_scalar hA hA' hB hB'

/-- **[BDKDE06, §7.3], p. 15, formally**: the mixed terms cancel with the convolutions of Definition
4.3. -/
theorem section_7_3_formal_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {μ : ℂ}
    (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0)
    (hA' : Complex.Gamma ((finrank ℝ V - μ) / 2) ≠ 0)
    (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0)
    (hB' : Complex.Gamma ((finrank ℝ V - μ + 1) / 2) ≠ 0) :
    (zPlus μ * powConstA V μ * fundConstU V μ) •
        utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ) -
      (zMinus μ * powConstB V μ * fundConstT V μ) •
        utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ) = 0 :=
  fundamental_complex_formal_vector v hA hA' hB hB'

/-- **[BDKDE06, §7.3], p. 16**: the natural powers are included, `μ = 2l`: `C_T = Γ(m/2 −
l)/(2^{2l}π^{m/2+l})`, `C_U = 0`, (7.13). -/
theorem section_7_3_includes_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l : ℕ) :
    fundConstT V (2 * l) = Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹ ∧
      fundConstU V (2 * l) = 0 :=
  fundConst_two_mul l

/-- **[BDKDE06, §7.3], p. 16**: `μ = 2l + 1`: `C_T = 0`, `C_U = −Γ(m/2 − l)/(2^{2l+1}π^{m/2+l+1})`,
(7.14). -/
theorem section_7_3_includes_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l : ℕ) :
    fundConstT V (2 * l + 1) = 0 ∧
      fundConstU V (2 * l + 1) = -(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹) :=
  fundConst_two_mul_add_one l

/-- **[BDKDE06, §7.4], p. 16**: `E_{−m−2l} = ∂^{m+2l}δ = (−Δ)^{m/2+l}δ` lies in the `T*` family:
`T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡδ`. -/
theorem section_7_4_tStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (φ : 𝓢(V, ℂ)) :
    tStar V (-(finrank ℝ V : ℂ) - 2 * l) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) :=
  tStar_neg_finrank_sub_two_mul l φ

/-- **[BDKDE06, §7.4], p. 16**: `∂(−Δ)ˡδ` lies in the `U*` family: `⟨U*_{−m−2l−1}⟩_v =
π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂_v(−Δ)ˡδ`, up to the sign of the pairing. -/
theorem section_7_4_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} φ)) 0) :=
  uStar_neg_finrank_sub_two_mul_sub_one l v φ

/-! ### §8: historical comment, pp. 16–17 -/

/-- **[BDKDE06, §8], p. 17**: Horváth's kernels `N⃗_α = −∇R_{α+1}`, for `α ≠ m − 1` (where
`R_{α+1}` is Riesz's logarithmic kernel), are the Clifford distributions
`Γ((m − α + 1)/2)/(2^απ^{(α+m+1)/2}) U*_{α−m}`, in each direction `v`. -/
theorem section_8_horvath {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α : ℝ} (hα : α ≠ finrank ℝ V - 1) (v : V) :
    -∂_{v} (rieszStar (V := V) (α + 1)) =
      ((Real.Gamma ((finrank ℝ V - α + 1) / 2) / (2 ^ α * π ^ ((α + finrank ℝ V + 1) / 2)) : ℝ)
        : ℂ) • uStar V v ((α : ℂ) - finrank ℝ V) :=
  neg_lineDerivOp_rieszStar hα v

/-- **[BDKDE06, §8], p. 17**: for `Re α > 0`, Horváth's kernel `N⃗_α = −J_α =
Γ((m − α + 1)/2)/(2^απ^{(α+m+1)/2}) U*_{α−m}` is the locally integrable function
`Γ((m − α + 1)/2)/(2^απ^{m/2}Γ((α + 1)/2)) x/r^{m−α+1}`, in the direction `v`. -/
theorem section_8_horvath_function {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {γ : ℂ} (hγ : 0 < γ.re) :
    IsFunctionDist (-rieszKernelJ V v γ) (fun x => Complex.Gamma ((finrank ℝ V - γ + 1) / 2) *
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma ((γ + 1) / 2))⁻¹ *
        (((⟪x, v⟫_ℝ : ℝ) : ℂ) / (‖x‖ : ℂ) ^ (finrank ℝ V - γ + 1))) :=
  isFunctionDist_neg_rieszKernelJ v hγ

/-- **[BDKDE06, §8], p. 17**: Horváth's `N⃗_α ∗ N⃗_β = −R_{α+β}`, the convolution taken in the sense
of the scalar product, with `N⃗_γ = −J_γ`: `∑ᵢ J_{α,i} ∗ J_{β,i} = −R_{α+β}`, genuine for `Re α, Re
β, Re (α + β) < m`. -/
theorem section_8_horvath_convolution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) {a b : ℂ} (ha : a.re < finrank ℝ V)
    (hb : b.re < finrank ℝ V) (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolutionSum (fun i => rieszKernelJ V (e i) a) (fun i => rieszKernelJ V (e i) b)
      (-rieszKernel V (a + b)) :=
  isTemperedConvolutionSum_rieszKernelJ e ha hb hab

/-! ### Errata -/

/-- **Erratum to [BDKDE06, §6, the multiplication operators (ii)], p. 12**, as printed (as in
[BDKDE04b]): `iω T*_{−λ−m} = −iλ/(2π) U*_{−λ−m}` fails at `λ = −1`. -/
theorem section_6_mult_ii_t_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {v : V} (hv : v ≠ 0) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (iomegaStar V v) (tStar V (-s - finrank ℝ V))
      ((-Complex.I * s / (2 * π)) • uStar V v (-s - finrank ℝ V)) :=
  iomega_tStar_printed hv

/-- **Erratum to [BDKDE06, §6, the multiplication operators (ii)], p. 12**, as printed (as in
[BDKDE04b]): `iω U*_{−λ−m} = −iT*_{−λ−m}` fails at `λ = −1`. -/
theorem section_6_mult_ii_u_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProductSum (fun i => iomegaStar V (b i))
      (fun i => uStar V (b i) (-s - finrank ℝ V)) (Complex.I • tStar V (-s - finrank ℝ V)) :=
  iomega_uStar_printed b

/-- **Erratum to [BDKDE06, §6, the multiplication operators (iv)], p. 12**, as printed (as in
[BDKDE04b]): `r T*_{−λ−m} = −λ/(2π) T*_{−λ−m+1}` fails at `λ = −1`. -/
theorem section_6_mult_iv_t_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (rStar V) (tStar V (-s - finrank ℝ V))
      ((-s / (2 * π)) • tStar V (-s - finrank ℝ V + 1)) :=
  r_tStar_printed

/-- **Erratum to [BDKDE06, §6, the multiplication operators (iv)], p. 12**, as printed (as in
[BDKDE04b]): `r U*_{−λ−m} = (1 − λ)/(2π) U*_{−λ−m+1}` fails at `λ = −1`. -/
theorem section_6_mult_iv_u_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {v : V} (hv : v ≠ 0) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (rStar V) (uStar V v (-s - finrank ℝ V))
      (((1 - s) / (2 * π)) • uStar V v (-s - finrank ℝ V + 1)) :=
  r_uStar_printed hv

/-- **Erratum to [BDKDE06, §6, the operators in the families (iii)], p. 12**, as printed (as in
[BDKDE04b]): `Δδ = 4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2}` fails; the sign is `−`. -/
theorem section_6_ops_iii_laplace_delta_printed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    Δ (TemperedDistribution.delta (0 : V)) ≠
      ((4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1) : ℝ) : ℂ) •
        tStar V (-(finrank ℝ V : ℂ) - 2) :=
  laplacian_delta_printed

/-- **Erratum to [BDKDE06, §7.2], p. 14**, as printed (as in [BDKDE04]): `E_m = −1/(2^{m−1}Γ(m/2))
ln r` is not a fundamental solution of `∂^m`, `m = 2(j + 1)`; the constant is
`−1/(2^{m−1}π^{m/2}Γ(m/2))` (`section_7_2_E_m`): the printed one gives `π^{m/2}δ`. -/
theorem section_7_2_E_m_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) :
    ¬ ∀ φ : 𝓢(V, ℂ), -1 / (2 ^ (finrank ℝ V - 1) * Complex.Gamma ((finrank ℝ V : ℂ) / 2)) *
      ∫ x, Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1] φ) x = φ 0 :=
  fundamental_even_dim_m_printed hm

/-- **Erratum to [BDKDE06, Proposition 7.1], p. 14**, as printed (as in [BDKDE04]): with `p₀ =
−1/(2^{m−1}Γ(m/2))`, `E_{m+2} = (p₂ ln r + q) T*_2` is not a fundamental solution of `∂^{m+2}`; `p₀
= −1/(2^{m−1}π^m)` (`proposition_7_1_even`): in dimension `m = 2` the printed one gives `π²δ`. -/
theorem proposition_7_1_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (hm : finrank ℝ V = 2) (q : ℂ) :
    ¬ ∀ φ : 𝓢(V, ℂ), (-1 / (4 * π)) ^ 1 * pZeroPrinted (finrank ℝ V) / (Nat.factorial 1) *
        (radialNormalizer V (2 * ((1 : ℕ) : ℂ)) * ∫ x, (‖x‖ : ℂ) ^ (2 * ((1 : ℕ) : ℂ)) *
          Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[1 + 1 + 0] φ) x) +
      q * tStar V (2 * ((1 : ℕ) : ℂ)) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[1 + 1 + 0] φ) = φ 0 :=
  fundamental_even_dim_log_printed hm q

end CliffordAnalysis.BDKDE06
