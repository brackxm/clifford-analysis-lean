/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.LogFundamental

/-!
# [BDKDE04]: On the fundamental solution of complex powers of the Dirac operator

F. Brackx, B. De Knock, H. De Schepper and D. Eelbode, "On the fundamental solution of complex
powers of the Dirac operator and the convolution and product of distributions in Euclidean space",
preprint, Ghent University, c. 2004 (16 pp.), cited as [5] ("submitted") by [BDeS05].  No published
version is recorded: zbMATH (`api.zbmath.org`, all papers of Brackx–De Knock, of Brackx–Eelbode and
the title words) and Crossref (title and author queries) list the authors' joint papers of 2005–2010
(among them "A calculus scheme for Clifford distributions", Tokyo J. Math. 29 (2006)) but none with
this title or content.  Cited by the preprint's pages, "p. N".  A second version, "On the fundamental
solution of complex powers of the Dirac operator" (17 pp.), cited as **[BDKDE04b]**, rewrites §§3–5
(Riesz potentials of the second kind, Proposition 4.1 for the convolution of `T*`, comments A–D, the
definitions with their exceptional sets, Remark 4.4 on `I^λ`, `J^λ`), adds §6 on the operators linking
`T*_λ` and `U*_λ`, §7.4 (`μ = −m − k`) and §8 (history); its results not in [BDKDE04] are stated
here, cited by its pages.  The `.tex` files of both versions were read as data.

[BDKDE04]: §1, pp. 1–2: introduction.  §2, pp. 2–3: Clifford analysis.  §3, p. 4: `T*_λ`, `U*_λ`,
properties (i)–(vi).  §4, pp. 5–10: the Riesz potential (4.1), the sets `Φ_m`, `S_m`, `Ψ₃`, `Ψ₄`, `Ω`,
Theorem 4.1, Lemmas 4.2–4.3 with (4.4), Remark 4.4, Lemma 4.5, Definition 4.6, Remark 4.7, Theorem
4.8, Definition 4.9, Corollary 4.10.  §5, p. 11: Proposition 5.1, Definition 5.2, Remark 5.3.  §6,
pp. 12–15: the kernel of `∂^μ`; §6.1, p. 12: `μ = 1, …, m − 1`; §6.2, pp. 12–14: `μ = m + k`, odd and
even `m`, Proposition 6.1; §6.3, pp. 14–15: `μ ∉ ℕ`.  [BDKDE04b]: §3, pp. 3–5; §4, pp. 5–8; §5,
pp. 9–10; §6, pp. 10–12; §7, pp. 12–15; §8, pp. 15–16.

The setting: `ℝ^m` with `R_{0,m}`, `∂ = ∑ eⱼ∂ⱼ`, `∂² = −Δ`, `F[f](y) = ∫ f(x)e^{−2πi⟨x, y⟩} dx`
(mathlib's `𝓕`).  The library's: `ℝ^m` is a finite-dimensional real inner product space `V`,
`m = finrank ℝ V ≥ 1`; `T*_λ = tStar V λ`, the coordinate of `U*_λ` in the direction `v` is
`uStar V v λ` ([BDeS04b], `ClassicalAnalysis/NormalizedRadial/Fourier.lean`), every complex `λ`;
`c_m(α, β) = convConst V α β`; `Ω = convOmegaSet m`; the convolutions of Definitions 4.6 and 4.9 are
`ttConv`, `utConv`, `uuConv`; `z^±_μ = zPlus μ`, `zMinus μ`, `a_μ = powConstA V μ`, `b_μ = powConstB V μ`,
the kernel of `∂^μ` has scalar part `diracPowScalar V μ` and vector part `diracPowVector V v μ`;
`C_T = fundConstT V μ`, `C_U = fundConstU V μ`; `p_{2k} = pEven m k`, `p_{2k+1} = pOdd m k`,
`q_{2k} = qEven m k`, `q_{2k+1} = qOdd m k` (`ClassicalAnalysis/PotentialTheory/LogFundamental.lean`).

Where the formal statement departs from the paper:

* **genuine convolutions and products** are read on the Fourier side
  (`ClassicalAnalysis/DistributionTheory/TemperedProduct.lean`): `R = P · Q` is a genuine product when `P`, `Q` are
  locally integrable functions whose product is one (tested against every Schwartz function), or one
  factor is a smooth function of temperate growth; `W = S ∗ T` is a genuine convolution when
  `F W = F S · F T` is.  The paper's "convolution in the classical sense" (4.6) is read this way;
  the genuine convolution is unique (`IsTemperedConvolution.unique`).  On `Re α < 0`, `Re β < 0`,
  `Re (α + β) < −m` (which contains `Φ_m`, `Ψ₃ ∖ S_m`, `Ψ₄ ∖ S_m` with no condition on `m`) and for
  `α` or `β` in `−m − 2ℕ` the convolutions are genuine;
* `c_m(α, β)` has double poles: at `α = −m − 2k`, `β = 2j`, `j ≥ k`, `Γ(k − β/2)/Γ(−β/2)` is `∞/∞`.
  Theorem 4.1 is stated where `c_m(α, β)` is finite, `α + β + m ∉ 2ℕ` (the restriction of [BDKDE04b],
  `S_{m,1}`, `S_{m,2}`); Lemma 4.3 for every `β`, with `c_m(−m − 2k, β)` read by continuity as
  `π^{m/2}∏_{j<k}(j − β/2)/Γ(m/2 + k)` (`pochConst`), equal to the Gamma quotient where it is finite;
  likewise (4.4) with `∏_{j<k}(λ/2 − j)` for `Γ(λ/2 + 1)/Γ(λ/2 − k + 1)`;
* Definitions 4.6 and 4.9 are defined for every `(α, β)` with mathlib's `Γ` (`1/Γ` entire); Corollary
  4.10 is stated for `∂` in a direction and in an orthonormal basis (`∂^l` is its iterate), where the
  constants are finite (`α + β + m ≠ 0`), as [BDKDE04b] says "as long as the distributions involved are
  defined";
* Clifford-valued identities are stated through their components: the scalar part `−∑ᵢ XᵢYᵢ` of a
  product or convolution of two vectors, its bivector part, the vector components;
* Proposition 5.1 for `T*_α · U*_β`, `U*_α · T*_β`, `U*_α · U*_β` is stated under the hypothesis its
  proof gives, `(−β − m + 1, −α − m) ∈ Ω` (resp. the analogues), not the printed `(−α − m, −β − m) ∈ Ω`,
  which is that of `T*_α · T*_β` and does not make, e.g., `T*_{−m−2} · U*_0 = cΔδ · ω` a product;
* §6: the powers `∂^μ` are the convolution operators of the kernel; for natural `μ` they are
  `(−Δ)ˡ`, `(−Δ)ˡ∂`, and `∂^μE = δ` is stated as `(−Δ)ˡE = δ`, resp. `(−Δ)ˡ(−∑ᵢ ∂ᵢEᵢ) = δ` with the
  bivector part; §6.3 ("at least formally", abstract) is stated twice: genuinely for `|Re μ| < m`,
  where all four convolutions are genuine, and formally, with the convolutions of Definitions 4.6
  and 4.9, for every `μ` at which `Γ((m ± μ)/2)`, `Γ((m ± μ + 1)/2)` are finite; for `|Re μ| ≥ m`,
  `μ ∉ ℕ`, one factor of `F K_μ · F E_μ` is not a function and the convolution `K_μ ∗ E_μ` is not
  genuine;
* the Riesz potentials `I^γ`, `J^γ` are the convolutions with `rieszKernel V γ`, `rieszKernelJ V v γ`
  (complex `γ`; `rieszStar` of [BDeS04b] at real `γ`); [BDKDE04b] Remark 4.4 is stated on the
  kernels, genuinely, for `Re λ, Re μ, Re (λ + μ) < m`;
* [BDKDE04b, §6]: `𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}` (`hilbertKernelStar`),
  `𝓗∂ = 2πΓ((m + 1)/2)/π^{(m+1)/2} T*_{−m−1}`, `iω`, `r` as `iΓ((m+1)/2)/π^{(m+1)/2} U*_0`,
  `Γ((m+1)/2)/π^{(m+1)/2} T*_1` (the paper's own identities); the transforms are stated where they are
  genuine, `Re λ < 0` (the paper: "as long as `Re λ ≤ 2`"); `∂δ ∗ X = ∂X`, `Δδ ∗ X = ΔX` are the
  derivatives of §3;
* §6.2, even `m`: the logarithmic fundamental solutions are stated by their pairings, `⟨E, (−Δ)^{m/2+k}φ⟩
  = φ(0)` with `⟨(p ln r + q)T*_{2k}, ψ⟩ = pN(2k)∫|x|^{2k} ln|x| ψ + q⟨T*_{2k}, ψ⟩` (`N(s)` the normalizer
  of `T*_s`), and for `U*_{2k+1}` the scalar part and the bivector part of `∂E`; they hold for every `q`
  (the `q`-term is killed by `(−Δ)^{m/2+k}`), so in particular for the printed `q_k`, and with
  `p₀ = −1/(2^{m−1}π^m)`, the printed `p₀` being refuted; Proposition 6.1's index `E_{m+2k−1}`, `k ≥ 1`,
  is written `E_{m+2k+1}`, `k ≥ 0`; the recurrences (6.19), (6.20) of the proof are stated for the closed
  forms (6.18), not derived from `∂(p ln r + q)T*_{2k} = E_{m+2k−1}`;
* [BDKDE04b, §7.4]: `E_{−m−k} = ∂^{m+k}δ` lies in the `T*` or `U*` family, stated through
  `T*_{−m−2l}`, `U*_{−m−2l−1}` as multiples of `(−Δ)ˡδ`, `∂(−Δ)ˡδ`; `∂^{−m−k}E_{−m−k} = δ` is the
  fundamental solution property of §6.2;
* the second line of the kernel of `∂^μ` (`2^μ/π^{m/2} Fp |x|^{−μ−m}[…]`) is `T*_s = π^{(s+m)/2}/Γ((s+m)/2)
  Fp r^s`, [BDeS04b] (`tStar_testSchwartz_eq_finitePartCont`).

Not stated:

* definitions: `T*_λ`, `U*_λ`, `Σ⁽⁰⁾`, `Σ⁽¹⁾`, `𝒫_T^γ`, `𝒫_U^γ`, `J^γ`, `Ω` and its parts, Definitions 4.6,
  4.9, 5.2, `∂^μ`, `C_T`, `C_U`, `p_k`, `q_k`; [BDKDE04b]'s `R_{m+2l}` with `A_{m,l}` and Horváth's
  `N⃗_α` (cited from Riesz and Horváth; `R_{−2l}` and `N⃗_α` are [BDeS04b]'s `rieszStar_neg_two_mul`,
  `neg_lineDerivOp_rieszStar`);
* background cited from sources the library does not formalize: Helgason's Proposition 2.36 (used in
  Lemma 4.2's proof; Lemma 4.2 itself is proved here);
* the proofs' intermediate displays (Lemma 4.5's application of `Δˡ`, Corollary 4.10's quotients),
  which the statements above contain;
* commentary: §§1–2, Remark 4.7, the remark before Definition 5.2, the "pole" remarks on `I^γ`,
  `J^γ`, `N⃗_α`, [BDKDE04b] comment B ("not `L₁^loc` anymore"), §6's closing summary, §8's history.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDKDE04]'s reference key.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

open ClassicalAnalysis

namespace CliffordAnalysis.BDKDE04

/-- **[BDKDE04, §3 (i)], p. 4**: `x T*_λ = (λ + m)/(2π) U*_{λ+1}`, in the direction `v`. -/
theorem section_3_x_tStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    innerCoordMul V v (tStar V s) = ((s + (finrank ℝ V : ℂ)) / (2 * π)) • uStar V v (s + 1) :=
  innerCoordMul_tStar v s

/-- **[BDKDE04, §3 (ii)], p. 4**: `x U*_λ = −T*_{λ+1}`, the scalar part `∑ᵢ xᵢU*ᵢ = T*_{λ+1}`. -/
theorem section_3_x_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (uStar V (b i) s) = tStar V (s + 1) :=
  sum_innerCoordMul_uStar b s

/-- **[BDKDE04, §3 (ii)], p. 4**: `x U*_λ = U*_λ x`, the bivector part. -/
theorem section_3_x_uStar_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (s : ℂ) :
    innerCoordMul V u (uStar V v s) = innerCoordMul V v (uStar V u s) :=
  innerCoordMul_uStar_comm u v s

/-- **[BDKDE04, §3 (iii)], p. 4**: `∂T*_λ = λU*_{λ−1}`, in the direction `v`. -/
theorem section_3_dirac_tStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) : ∂_{v} (tStar V s) = s • uStar V v (s - 1) :=
  lineDerivOp_tStar v s

/-- **[BDKDE04, §3 (iv)], p. 4**: `∂U*_λ = U*_λ∂ = −2πT*_{λ−1}`, the scalar part. -/
theorem section_3_dirac_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, ∂_{b i} (uStar V (b i) s) = (2 * π : ℂ) • tStar V (s - 1) :=
  sum_lineDerivOp_uStar b s

/-- **[BDKDE04, §3 (iv)], p. 4**: `∂U*_λ = U*_λ∂`, the bivector part. -/
theorem section_3_dirac_uStar_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (s : ℂ) : ∂_{u} (uStar V v s) = ∂_{v} (uStar V u s) :=
  lineDerivOp_uStar_comm u v s

/-- **[BDKDE04, §3 (v)], p. 4**: `F[T*_λ] = T*_{−λ−m}`. -/
theorem section_3_fourier_tStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (s : ℂ) : 𝓕 (tStar V s) = tStar V (-s - finrank ℝ V) :=
  fourier_tStar s

/-- **[BDKDE04, §3 (vi)], p. 4**: `F[U*_λ] = −iU*_{−λ−m}`. -/
theorem section_3_fourier_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    𝓕 (uStar V v s) = (-Complex.I) • uStar V v (-s - finrank ℝ V) :=
  fourier_uStar v s

/-- **[BDKDE04b, §3 (iii)], p. 5**: `ΔT*_λ = 2πλT*_{λ−2}`. -/
theorem section_3_laplacian_tStar_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (s : ℂ) : Δ (tStar V s) = (2 * π * s) • tStar V (s - 2) :=
  laplacian_tStar s

/-- **[BDKDE04b, §3 (iii)], p. 5**: `ΔU*_λ = 2π(λ − 1)U*_{λ−2}`. -/
theorem section_3_laplacian_uStar_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) : Δ (uStar V v s) = (2 * π * (s - 1)) • uStar V v (s - 2) :=
  laplacian_uStar v s

/-- **[BDKDE04b, §3], p. 5**: `λ ↦ T*_λ` and `λ ↦ U*_λ` are holomorphic into `S′`: on each Schwartz
`φ`, entire. -/
theorem section_3_holomorphic_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun s => tStar V s φ) ∧ Differentiable ℂ (fun s => uStar V v s φ) :=
  ⟨differentiable_tStar φ, differentiable_uStar v φ⟩

/-- **[BDKDE04, (4.1)], p. 5**: for `Re γ > 0`, `𝒫_T^γ[f] = T*_{γ−m} ∗ f = π^{γ/2}/Γ(γ/2) ∫ |x −
u|^{γ−m} f(u) dV(u)`. -/
theorem section_4_riesz_potential {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {γ : ℂ} (hγ : 0 < γ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (γ - finrank ℝ V)) f y =
      (π : ℂ) ^ (γ / 2) * (Complex.Gamma (γ / 2))⁻¹ *
        ∫ u, (‖y - u‖ : ℂ) ^ (γ - finrank ℝ V) * f u :=
  temperedConvolve_tStar_sub_finrank hγ f y

/-- **[BDKDE04, (4.1)], p. 5**: `𝒫_T^γ = 2^γπ^{(γ+m)/2}/Γ((m − γ)/2) I^γ` for `γ ≠ m + 2k`, `I^γ`
the convolution with Riesz's (Helgason's) kernel `R_γ`. -/
theorem section_4_riesz_potential_helgason {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {γ : ℂ} (h : Complex.Gamma ((finrank ℝ V - γ) / 2) ≠ 0) :
    tStar V (γ - finrank ℝ V) =
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V) / 2) * (Complex.Gamma ((finrank ℝ V - γ) / 2))⁻¹) •
        rieszKernel V γ :=
  tStar_eq_smul_rieszKernel h

/-- **[BDKDE04, §4], p. 5**: `γ ↦ 𝒫_T^γ[f]` is entire, so its relation to `I^γ` extends to `γ = m +
2k` by continuity. -/
theorem section_4_riesz_potential_entire {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (f : 𝓢(V, ℂ)) (y : V) :
    Differentiable ℂ (fun γ : ℂ => temperedConvolve (tStar V (γ - finrank ℝ V)) f y) :=
  differentiable_temperedConvolve_tStar f y

/-- **[BDKDE04, §4], p. 5**: `𝒫_T^{−2l}[f] = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡ f`. -/
theorem section_4_riesz_potential_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (-(finrank ℝ V : ℂ) - 2 * l)) f y =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] f) y) :=
  temperedConvolve_tStar_neg_sub_two_mul l f y

/-- **[BDKDE04b, §3], p. 5**: for `Re γ > 0`, `𝒫_U^γ[f] = U*_{γ−m} ∗ f = π^{(γ+1)/2}/Γ((γ+1)/2) ∫ |x
− u|^{γ−m} ω(x − u) f(u) dV(u)`, in the direction `v`. -/
theorem section_3_riesz_second_kind_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {γ : ℂ} (hγ : 0 < γ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (γ - finrank ℝ V)) f y =
      (π : ℂ) ^ ((γ + 1) / 2) * (Complex.Gamma ((γ + 1) / 2))⁻¹ *
        ∫ u, (‖y - u‖ : ℂ) ^ (γ - finrank ℝ V) * ((⟪y - u, v⟫_ℝ / ‖y - u‖ : ℝ) : ℂ) * f u :=
  temperedConvolve_uStar_sub_finrank v hγ f y

/-- **[BDKDE04b, §3], p. 5**: `𝒫_U^{−2l−1}[f] = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂^{2l+1}f`, in
the direction `v`. -/
theorem section_3_riesz_second_kind_neg_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1)) f y =
      -(((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} f)) y)) :=
  temperedConvolve_uStar_neg_sub_two_mul_sub_one l v f y

/-- **[BDKDE04b, §3], p. 5**: `γ ↦ 𝒫_U^γ[f]` is entire. -/
theorem section_3_riesz_second_kind_entire_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    Differentiable ℂ (fun γ : ℂ => temperedConvolve (uStar V v (γ - finrank ℝ V)) f y) :=
  differentiable_temperedConvolve_uStar v f y

/-- **[BDKDE04, Theorem 4.1], p. 6**: for `(α, β) ∈ Ω`, `T*_α ∗ T*_β` is a genuine convolution and
`T*_α ∗ T*_β = c_m(α, β) T*_{α+β+m}`, `c_m(α, β) = π^{m/2}Γ(−(α + β + m)/2)/(Γ(−α/2)Γ(−β/2))` (where
finite: `α + β + m ∉ 2ℕ`). -/
theorem theorem_4_1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (α, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β) (convConst V α β • tStar V (α + β + finrank ℝ V)) :=
  isTemperedConvolution_tStar_tStar_of_mem h hdef

/-- **[BDKDE04, Lemma 4.2], p. 6**: Theorem 4.1 on `Φ_m` (in fact on `Re α < 0`, `Re β < 0`, `Re (α
+ β) < −m`). -/
theorem lemma_4_2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (hα : α.re < 0) (hβ : β.re < 0)
    (hαβ : (α + β).re < -(finrank ℝ V : ℝ)) :
    IsTemperedConvolution (tStar V α) (tStar V β) (convConst V α β • tStar V (α + β + finrank ℝ V)) :=
  isTemperedConvolution_tStar_tStar hα hβ hαβ

/-- **[BDKDE04, Lemma 4.3], p. 7**: for every `β` and `k`, `T*_{−m−2k} ∗ T*_β = c_m(−m − 2k, β)
T*_{β−2k}`, a genuine convolution, `c_m(−m − 2k, β) = π^{m/2}∏_{j<k}(j − β/2)/Γ(m/2 + k)`. -/
theorem lemma_4_3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (k : ℕ) (β : ℂ) :
    IsTemperedConvolution (tStar V (-(finrank ℝ V : ℂ) - 2 * k)) (tStar V β)
      (pochConst V (-β / 2) k • tStar V (β - 2 * k)) :=
  isTemperedConvolution_tStar_neg_sub_two_mul k β

/-- **[BDKDE04, Lemma 4.3], p. 7**: the constant is `c_m(−m − 2k, β)` where the Gamma quotient is
finite. -/
theorem lemma_4_3_const {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (k : ℕ) (β : ℂ) (h : ∀ n : ℕ, β - 2 * k ≠ 2 * n) :
    convConst V (-(finrank ℝ V : ℂ) - 2 * k) β = pochConst V (-β / 2) k :=
  convConst_neg_finrank_sub_two_mul k β h

/-- **[BDKDE04, (4.4)], p. 7**: `Δᵏ T*_λ = (4π)ᵏ Γ(λ/2 + 1)/Γ(λ/2 − k + 1) T*_{λ−2k}`, the quotient
being `∏_{j<k}(λ/2 − j)`, for every `λ`. -/
theorem lemma_4_3_laplacian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (k : ℕ) (s : ℂ) :
    (fun T : 𝓢'(V, ℂ) => Δ T)^[k] (tStar V s) =
      ((4 * π) ^ k * ∏ j ∈ Finset.range k, (s / 2 - j)) • tStar V (s - 2 * k) :=
  laplacian_iterate_tStar k s

/-- **[BDKDE04, Remark 4.4], p. 7**: the roles of `α`, `β` in Lemma 4.3 exchanged. -/
theorem remark_4_4 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (α : ℂ) (l : ℕ) :
    IsTemperedConvolution (tStar V α) (tStar V (-(finrank ℝ V : ℂ) - 2 * l))
      (pochConst V (-α / 2) l • tStar V (α - 2 * l)) :=
  (isTemperedConvolution_tStar_neg_sub_two_mul l α).symm

/-- **[BDKDE04, Theorem 4.8 (i)], p. 9**: for `(α + 1, β) ∈ Ω`, `U*_α ∗ T*_β = T*_β ∗ U*_α = c_m(α −
1, β) U*_{α+β+m}`, genuine convolutions (where finite). -/
theorem theorem_4_8_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (α + 1, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedConvolution (uStar V v α) (tStar V β)
        (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) ∧
      IsTemperedConvolution (tStar V β) (uStar V v α)
        (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) :=
  isTemperedConvolution_uStar_tStar_of_mem v h hdef

/-- **[BDKDE04, Theorem 4.8 (ii)], p. 9**: for `(α + 1, β + 1) ∈ Ω`, `U*_α ∗ U*_β = −2π/(α + β + m)
c_m(α − 1, β − 1) T*_{α+β+m}`, the scalar part `−∑ᵢ U*_{α,bᵢ} ∗ U*_{β,bᵢ}`, genuine (where finite).
-/
theorem theorem_4_8_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {α β : ℂ}
    (h : (α + 1, β + 1) ∈ convOmegaSet (finrank ℝ V)) (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      ((-convConstUU V α β) • tStar V (α + β + finrank ℝ V)) :=
  isTemperedConvolutionSum_uStar_uStar_of_mem b h hdef

/-- **[BDKDE04, Theorem 4.8 (ii)], p. 9**: the bivector part vanishes, `⟨U*_α⟩_u ∗ ⟨U*_β⟩_v =
⟨U*_α⟩_v ∗ ⟨U*_β⟩_u`. -/
theorem theorem_4_8_ii_bivector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) {α β : ℂ} (h : (α + 1, β + 1) ∈ convOmegaSet (finrank ℝ V)) :
    ∃ W, IsTemperedConvolution (uStar V u α) (uStar V v β) W ∧
      IsTemperedConvolution (uStar V v α) (uStar V u β) W :=
  exists_isTemperedConvolution_uStar_uStar_comm_of_mem u v h

/-- **[BDKDE04, Theorem 4.8 (ii)], p. 9, and [BDKDE04b, (4.4)], p. 8**: `−2π/(α + β + m) c_m(α − 1,
β − 1) = π^{m/2+1}Γ(−(α + β + m)/2)/(Γ((1 − α)/2)Γ((1 − β)/2))`. -/
theorem theorem_4_8_ii_const {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α β : ℂ) (h : α + β + finrank ℝ V ≠ 0) :
    convConstUU V α β = -2 * π / (α + β + finrank ℝ V) * convConst V (α - 1) (β - 1) :=
  convConstUU_eq α β h

/-- **[BDKDE04, (4.9)], p. 9**: `∂(T*_{α+1} ∗ T*_β) = (α + 1)c_m(α − 1, β)U*_{α+β+m}`, in the
direction `v`, with the convolution of Definition 4.6. -/
theorem theorem_4_8_display {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : α + 1 + β + finrank ℝ V ≠ 0) :
    ∂_{v} (ttConv V (α + 1) β) = (α + 1) • utConv V v (α + 1 - 1) β :=
  (lineDerivOp_ttConv v h).1

/-- **[BDKDE04, Corollary 4.10 (i)], p. 10**: `T*_α ∗ T*_β = T*_β ∗ T*_α`. -/
theorem corollary_4_10_i_tt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (α β : ℂ) : ttConv V α β = ttConv V β α :=
  ttConv_comm α β

/-- **[BDKDE04, Corollary 4.10 (i)], p. 10**: `U*_α ∗ U*_β = U*_β ∗ U*_α`. -/
theorem corollary_4_10_i_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (α β : ℂ) : uuConv V α β = uuConv V β α :=
  uuConv_comm α β

/-- **[BDKDE04, Corollary 4.10 (i)], p. 10**: a genuine convolution is commutative. -/
theorem corollary_4_10_i_genuine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S T W : 𝓢'(V, ℂ)} (h : IsTemperedConvolution S T W) : IsTemperedConvolution T S W :=
  h.symm

/-- **[BDKDE04, Corollary 4.10 (ii)], p. 10**: for a genuine convolution, `∂(X₁ ∗ X₂) = (∂X₁) ∗ X₂ =
X₁ ∗ (∂X₂)`, in the direction `v`. -/
theorem corollary_4_10_ii_genuine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S T W : 𝓢'(V, ℂ)} (h : IsTemperedConvolution S T W) (v : V) :
    IsTemperedConvolution (∂_{v} S) T (∂_{v} W) ∧ IsTemperedConvolution S (∂_{v} T) (∂_{v} W) :=
  ⟨h.lineDerivOp_left v, h.lineDerivOp_right v⟩

/-- **[BDKDE04, Corollary 4.10 (ii)], p. 10**: `∂(T*_α ∗ T*_β) = (∂T*_α) ∗ T*_β = T*_α ∗ (∂T*_β)`
for the convolution of Definition 4.6, `α + β + m ≠ 0`. -/
theorem corollary_4_10_ii_tt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : α + β + finrank ℝ V ≠ 0) :
    ∂_{v} (ttConv V α β) = α • utConv V v (α - 1) β ∧
      ∂_{v} (ttConv V α β) = β • utConv V v (β - 1) α :=
  lineDerivOp_ttConv v h

/-- **[BDKDE04, Corollary 4.10 (ii)], p. 10**: `∂(U*_α ∗ T*_β) = (∂U*_α) ∗ T*_β = U*_α ∗ (∂T*_β)`,
the scalar part. -/
theorem corollary_4_10_ii_ut {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (α β : ℂ) :
    ∑ i, ∂_{b i} (utConv V (b i) α β) = (2 * π : ℂ) • ttConv V (α - 1) β ∧
      ∑ i, ∂_{b i} (utConv V (b i) α β) = (-β) • uuConv V α (β - 1) :=
  sum_lineDerivOp_utConv b α β

/-- **[BDKDE04, Corollary 4.10 (ii)], p. 10**: the bivector part of `∂(U*_α ∗ T*_β)` vanishes. -/
theorem corollary_4_10_ii_ut_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (α β : ℂ) : ∂_{u} (utConv V v α β) = ∂_{v} (utConv V u α β) :=
  lineDerivOp_utConv_comm u v α β

/-- **[BDKDE04, Corollary 4.10 (ii)], p. 10**: `∂(U*_α ∗ U*_β) = (∂U*_α) ∗ U*_β = U*_α ∗ (∂U*_β)`,
`α + β + m ≠ 0`. -/
theorem corollary_4_10_ii_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : α + β + finrank ℝ V ≠ 0) :
    ∂_{v} (uuConv V α β) = (-2 * π : ℂ) • utConv V v β (α - 1) ∧
      ∂_{v} (uuConv V α β) = (-2 * π : ℂ) • utConv V v α (β - 1) :=
  lineDerivOp_uuConv v h

/-- **[BDKDE04, Proposition 5.1], p. 11**: for `(−α − m, −β − m) ∈ Ω`, `T*_α · T*_β` is a genuine
product, `T*_α · T*_β = c_m(−α − m, −β − m) T*_{α+β}` (where finite). -/
theorem proposition_5_1_tt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (-α - finrank ℝ V, -β - finrank ℝ V) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n) :
    IsTemperedProduct (tStar V α) (tStar V β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) :=
  isTemperedProduct_tStar_tStar_of_mem h hdef

/-- **[BDKDE04, Proposition 5.1], p. 11**: `T*_α · U*_β = c_m(−α − m, −β − m − 1) U*_{α+β}`, genuine
under the hypothesis the proof gives, `(−β − m + 1, −α − m) ∈ Ω`. -/
theorem proposition_5_1_tu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (-β - finrank ℝ V + 1, -α - finrank ℝ V) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedProduct (tStar V α) (uStar V v β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V - 1) • uStar V v (α + β)) :=
  isTemperedProduct_tStar_uStar_of_mem v h hdef

/-- **[BDKDE04, Proposition 5.1], p. 11**: `U*_α · T*_β = c_m(−α − m − 1, −β − m) U*_{α+β}`. -/
theorem proposition_5_1_ut {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (-α - finrank ℝ V + 1, -β - finrank ℝ V) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedProduct (uStar V v α) (tStar V β)
      (convConst V (-α - finrank ℝ V - 1) (-β - finrank ℝ V) • uStar V v (β + α)) :=
  by rw [convConst_comm]; exact (isTemperedProduct_tStar_uStar_of_mem v h fun n hn =>
    hdef n (by linear_combination hn)).symm

/-- **[BDKDE04, Proposition 5.1], p. 11, and [BDKDE04b, (5.4)], p. 10**: `U*_α · U*_β = −2π/(α + β +
m) c_m(−α − m − 1, −β − m − 1) T*_{α+β} = −π^{m/2+1}Γ((α + β + m)/2)/(Γ((α + m + 1)/2)Γ((β + m +
1)/2)) T*_{α+β}`: the scalar part `∑ᵢ U*_{α,bᵢ} · U*_{β,bᵢ}` is minus it. -/
theorem proposition_5_1_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {α β : ℂ}
    (h : (-α - finrank ℝ V + 1, -β - finrank ℝ V + 1) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n) :
    IsTemperedProductSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      (convConstUU V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) :=
  isTemperedProductSum_uStar_uStar_of_mem b h hdef

/-- **[BDKDE04, Proposition 5.1], p. 11**: the products of the functions `T*_α`, `T*_β` (`Re α, Re
β, Re (α + β) > −m`). -/
theorem proposition_5_1_functions {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (hα : -(finrank ℝ V : ℝ) < α.re)
    (hβ : -(finrank ℝ V : ℝ) < β.re) (hαβ : -(finrank ℝ V : ℝ) < (α + β).re) :
    IsTemperedProduct (tStar V α) (tStar V β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) :=
  isTemperedProduct_tStar_tStar hα hβ hαβ

/-- **[BDKDE04, §5], p. 11**: `F[T*_{−α−m} ∗ T*_{−β−m}] = c_m(−α − m, −β − m) T*_{α+β}` for the
convolution of Definition 4.6, every `α`, `β`. -/
theorem section_5_fourier_defined {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (α β : ℂ) :
    𝓕 (ttConv V (-α - finrank ℝ V) (-β - finrank ℝ V)) =
      convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β) :=
  fourier_ttConv α β

/-- **[BDKDE04, Remark 5.3], p. 11**: the product is commutative. -/
theorem remark_5_3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {P Q R : 𝓢'(V, ℂ)} (h : IsTemperedProduct P Q R) : IsTemperedProduct Q P R :=
  h.symm

/-- **[BDKDE04b, Proposition 4.1], p. 6**: `T*_α ∗ T*_β = c_m(α, β) T*_{α+β+m}`, a genuine
convolution on `Ω` (comments A–C: on `Re α, Re β < 0`, `Re (α + β) < −m`, and for `α` or `β` in `−m
− 2ℕ`), where `c_m` is finite; off `Ω` by continuation (comment D), the convolution `ttConv` of the
definition that follows. -/
theorem proposition_4_1_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (α, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β) (ttConv V α β) :=
  isTemperedConvolution_tStar_tStar_ttConv h hdef

/-- **[BDKDE04b, Proposition 4.1], comment A, p. 7**: for `Re s > −m`, `T*_s` is the locally
integrable function `π^{(s+m)/2}/Γ((s+m)/2) |x|^s`; on `Φ_m` this applies to `T*_α`, `T*_β`,
`T*_{α+β+m}`. -/
theorem proposition_4_1_b_functions {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re) :
    IsFunctionDist (tStar V s) (fun x => radialNormalizer V s * (‖x‖ : ℂ) ^ s) :=
  isFunctionDist_tStar h

/-- **[BDKDE04b, Remark 4.4 (i)], p. 8, and Riesz's `R_λ ∗ R_μ = R_{λ+μ}` (§4, p. 6)**: `I^λ[I^μ[f]]
= I^{λ+μ}[f]`, a genuine convolution of the kernels for `Re λ, Re μ, Re (λ + μ) < m`. -/
theorem remark_4_4_i_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {a b : ℂ} (ha : a.re < finrank ℝ V) (hb : b.re < finrank ℝ V)
    (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolution (rieszKernel V a) (rieszKernel V b) (rieszKernel V (a + b)) :=
  isTemperedConvolution_rieszKernel ha hb hab

/-- **[BDKDE04b, Remark 4.4 (ii)], p. 8**: `J^λ[I^μ[f]] = I^μ[J^λ[f]] = J^{λ+μ}[f]` (printed
`I^{λ+μ}`, `remark_4_4_ii_b_printed`), a genuine convolution for `Re λ, Re μ, Re (λ + μ) < m`. -/
theorem remark_4_4_ii_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {a b : ℂ} (ha : a.re < finrank ℝ V) (hb : b.re < finrank ℝ V)
    (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolution (rieszKernelJ V v a) (rieszKernel V b) (rieszKernelJ V v (a + b)) :=
  isTemperedConvolution_rieszKernelJ_rieszKernel v ha hb hab

/-- **[BDKDE04b, Remark 4.4 (iii)], p. 8, and Horváth's `N⃗_λ ∗ N⃗_μ = −R_{λ+μ}` (§8, p. 16, `N⃗_γ =
−J_γ`)**: `J^λ[J^μ[f]] = I^{λ+μ}[f]`, the scalar part `−∑ᵢ J_{λ,i} ∗ J_{μ,i} = R_{λ+μ}`, genuine. -/
theorem remark_4_4_iii_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) {a b : ℂ} (ha : a.re < finrank ℝ V)
    (hb : b.re < finrank ℝ V) (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolutionSum (fun i => rieszKernelJ V (e i) a) (fun i => rieszKernelJ V (e i) b)
      (-rieszKernel V (a + b)) :=
  isTemperedConvolutionSum_rieszKernelJ e ha hb hab

/-- **[BDKDE04b, §§4, 8], pp. 6, 16**: Riesz's `R_α = Γ((m − α)/2)/(2^απ^{(α+m)/2}) T*_{α−m}` is
`rieszStar` of [BDeS04b] at real `α`. -/
theorem section_8_riesz_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (γ : ℝ) : rieszKernel V γ = rieszStar (V := V) γ :=
  rieszKernel_ofReal γ

/-- **[BDKDE04b, §6], p. 10**: `T_λ U_0 = U_0 T_λ = U_λ`, i.e. `T*_λ · U*_0 = c_m(−λ − m, −m − 1)
U*_λ`, a genuine product for `Re λ > −m`. -/
theorem section_6_t_u0_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : -(finrank ℝ V : ℝ) < s.re) :
    IsTemperedProduct (tStar V s) (uStar V v 0)
      (convConst V (-s - finrank ℝ V) (-0 - finrank ℝ V - 1) • uStar V v (s + 0)) :=
  isTemperedProduct_tStar_uStar v hs (by simpa using Module.finrank_pos) (by simpa using hs)

/-- **[BDKDE04b, §6], p. 11**: `𝓗[T*_λ] = −(1/√π)Γ((1 − λ)/2)/Γ(−λ/2) U*_λ`, a genuine convolution
for `Re λ < 0`. -/
theorem section_6_hilbert_t_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertKernelStar V v) (tStar V s)
      ((-(((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹)) •
        uStar V v s) :=
  isTemperedConvolution_hilbertKernelStar_tStar v hs

/-- **[BDKDE04b, §6], p. 11**: `𝓗[U*_λ] = −√πΓ(−λ/2)/Γ((1 − λ)/2) T*_λ`, the scalar part `−∑ᵢ 𝓗ᵢ ∗
U*ᵢ`, genuine for `Re λ < 0`. -/
theorem section_6_hilbert_u_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) (fun i => uStar V (b i) s)
      (((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹) •
        tStar V s) :=
  isTemperedConvolutionSum_hilbertKernelStar_uStar b hs

/-- **[BDKDE04b, §6 (iv)], p. 11**: `𝓗∂[T*_λ] = 2√πΓ((1 − λ)/2)/Γ(−λ/2) T*_{λ−1}`, genuine for `Re λ
< 0`. -/
theorem section_6_hilbert_dirac_t_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertDiracKernelStar V) (tStar V s)
      ((2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹) •
        tStar V (s - 1)) :=
  isTemperedConvolution_hilbertDiracKernelStar_tStar hs

/-- **[BDKDE04b, §6 (iv)], p. 11**: `𝓗∂[U*_λ] = 2√πΓ(1 − λ/2)/Γ((1 − λ)/2) U*_{λ−1}`, genuine for
`Re λ < 0`. -/
theorem section_6_hilbert_dirac_u_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertDiracKernelStar V) (uStar V v s)
      ((2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (1 - s / 2) *
        (Complex.Gamma ((1 - s) / 2))⁻¹) • uStar V v (s - 1)) :=
  isTemperedConvolution_hilbertDiracKernelStar_uStar v hs

/-- **[BDKDE04b, §6 (i)], p. 11**: `∂δ ∗ T*_λ = λU*_{λ−1}`, as `U*_{−m−1} ∗ T*_λ =
π^{m/2}(−λ/2)/Γ(m/2 + 1) U*_{λ−1}` with `∂δ = −2Γ(m/2 + 1)/π^{m/2} U*_{−m−1}`, genuine for every
`λ`. -/
theorem section_6_dirac_delta_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    IsTemperedConvolution (uStar V v (-(finrank ℝ V : ℂ) - 2 * (0 : ℕ) - 1)) (tStar V s)
      (pochConst V (-s / 2) (0 + 1) • uStar V v (s - 2 * (0 : ℕ) - 1)) :=
  isTemperedConvolution_uStar_neg_sub_two_mul_sub_one v 0 s

/-- **[BDKDE04b, §6 (i)], p. 11**: `∂δ = −2Γ(m/2 + 1)/π^{m/2} U*_{−m−1}`, in the direction `v`. -/
theorem section_6_dirac_delta_eq_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) :
    ∂_{v} (TemperedDistribution.delta (0 : V)) =
      ((-(2 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2)) : ℝ) : ℂ) •
        uStar V v (-(finrank ℝ V : ℂ) - 1) :=
  lineDerivOp_delta_eq_uStar v

/-- **[BDKDE04b, §6 (iii)], p. 11**: `Δδ = −4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2}` (printed with `+`,
`section_6_laplace_delta_b_printed`). -/
theorem section_6_laplace_delta_eq_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    Δ (TemperedDistribution.delta (0 : V)) =
      ((-(4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) : ℂ) •
        tStar V (-(finrank ℝ V : ℂ) - 2) :=
  laplacian_delta_eq_tStar

/-- **[BDKDE04b, §6], p. 11**: `ix = iΓ(m/2 + 1)/π^{m/2+1} U*_1`, in the direction `v`. -/
theorem section_6_ix_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) :
    IsFunctionDist ((Complex.I * Complex.Gamma (finrank ℝ V / 2 + 1) *
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1))⁻¹) • uStar V v 1)
      (fun x => Complex.I * ((⟪x, v⟫_ℝ : ℝ) : ℂ)) :=
  isFunctionDist_ix v

/-- **[BDKDE04b, §6], p. 11**: `iω = iΓ((m + 1)/2)/π^{(m+1)/2} U*_0`, in the direction `v`. -/
theorem section_6_iomega_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) :
    IsFunctionDist (iomegaStar V v) (fun x => Complex.I * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ)) :=
  isFunctionDist_iomegaStar v

/-- **[BDKDE04b, §6], p. 11**: `r² = Γ(m/2 + 1)/π^{m/2+1} T*_2`. -/
theorem section_6_rsq_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    IsFunctionDist ((Complex.Gamma (finrank ℝ V / 2 + 1) *
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1))⁻¹) • tStar V 2) (fun x => ((‖x‖ ^ 2 : ℝ) : ℂ)) :=
  isFunctionDist_rSq

/-- **[BDKDE04b, §6], p. 11**: `r = Γ((m + 1)/2)/π^{(m+1)/2} T*_1`. -/
theorem section_6_r_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    : IsFunctionDist (rStar V) (fun x => ((‖x‖ : ℝ) : ℂ)) :=
  isFunctionDist_rStar

/-- **[BDKDE04b, §6 (i)], p. 11**: `ix T*_{−λ−m} = −iλ/(2π) U*_{−λ−m+1}`. -/
theorem section_6_mult_i_t_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    Complex.I • innerCoordMul V v (tStar V (-s - finrank ℝ V)) =
      (-Complex.I * s / (2 * π)) • uStar V v (-s - finrank ℝ V + 1) :=
  ix_tStar v s

/-- **[BDKDE04b, §6 (i)], p. 11**: `ix U*_{−λ−m} = −iT*_{−λ−m+1}`, the scalar part. -/
theorem section_6_mult_i_u_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    -(Complex.I • ∑ i, innerCoordMul V (b i) (uStar V (b i) (-s - finrank ℝ V))) =
      (-Complex.I) • tStar V (-s - finrank ℝ V + 1) :=
  ix_uStar b s

/-- **[BDKDE04b, §6 (ii)], p. 11**: `iω T*_{−λ−m} = i(1/√π)Γ((1 − λ)/2)/Γ(−λ/2) U*_{−λ−m}` (printed
`−iλ/(2π)`), a genuine product for `Re λ < 0`. -/
theorem section_6_mult_ii_t_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (iomegaStar V v) (tStar V (-s - finrank ℝ V))
      ((Complex.I * (((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) *
        (Complex.Gamma (-s / 2))⁻¹)) • uStar V v (-s - finrank ℝ V)) :=
  isTemperedProduct_iomegaStar_tStar v hs

/-- **[BDKDE04b, §6 (ii)], p. 11**: `iω U*_{−λ−m} = −i√πΓ(−λ/2)/Γ((1 − λ)/2) T*_{−λ−m}` (printed
`−iT*_{−λ−m}`): `∑ᵢ (iω)ᵢ U*ᵢ` is minus it, a genuine product for `Re λ < 0`. -/
theorem section_6_mult_ii_u_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProductSum (fun i => iomegaStar V (b i)) (fun i => uStar V (b i) (-s - finrank ℝ V))
      ((Complex.I * ((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) *
        (Complex.Gamma ((1 - s) / 2))⁻¹)) • tStar V (-s - finrank ℝ V)) :=
  isTemperedProductSum_iomegaStar_uStar b hs

/-- **[BDKDE04b, §6 (iii)], p. 11**: `r² T*_{−λ−m} = −λ/(2π) T*_{−λ−m+2}`. -/
theorem section_6_mult_iii_t_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC 1) (tStar V (-s - finrank ℝ V)) =
      (-s / (2 * π)) • tStar V (-s - finrank ℝ V + 2) :=
  rSq_tStar s

/-- **[BDKDE04b, §6 (iii)], p. 11**: `r² U*_{−λ−m} = (1 − λ)/(2π) U*_{−λ−m+2}`. -/
theorem section_6_mult_iii_u_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC 1) (uStar V v (-s - finrank ℝ V)) =
      ((1 - s) / (2 * π)) • uStar V v (-s - finrank ℝ V + 2) :=
  rSq_uStar v s

/-- **[BDKDE04b, §6 (iv)], p. 11**: `r T*_{−λ−m} = (1/√π)Γ((1 − λ)/2)/Γ(−λ/2) T*_{−λ−m+1}` (printed
`−λ/(2π)`), a genuine product for `Re λ < 0`. -/
theorem section_6_mult_iv_t_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (rStar V) (tStar V (-s - finrank ℝ V))
      ((((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹) •
        tStar V (-s - finrank ℝ V + 1)) :=
  isTemperedProduct_rStar_tStar hs

/-- **[BDKDE04b, §6 (iv)], p. 11**: `r U*_{−λ−m} = (1/√π)Γ(1 − λ/2)/Γ((1 − λ)/2) U*_{−λ−m+1}`
(printed `(1 − λ)/(2π)`), a genuine product for `Re λ < 0`. -/
theorem section_6_mult_iv_u_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (rStar V) (uStar V v (-s - finrank ℝ V))
      ((((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma (1 - s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹) •
        uStar V v (-s - finrank ℝ V + 1)) :=
  isTemperedProduct_rStar_uStar v hs

/-- **[BDKDE04, §6], p. 12**: the scalar part `z⁺_μ a_μ T*_{−m−μ}` of the kernel of `∂^μ` has the
symbol `z⁺_μ(2π|ξ|)^μ`, `Re μ > −m`. -/
theorem section_6_kernel_symbol {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowScalar V μ) f y =
      𝓕⁻ (fun ξ => zPlus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ * 𝓕 f ξ) y :=
  temperedConvolve_diracPowScalar hμ f y

/-- **[BDKDE04, §6], p. 12**: the vector part `−z⁻_μ b_μ U*_{−m−μ}` of the kernel of `∂^μ` has the
symbol `iz⁻_μ(2π|ξ|)^μ ⟨ω, v⟩`. -/
theorem section_6_kernel_symbol_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowVector V v μ) f y =
      𝓕⁻ (fun ξ => Complex.I * zMinus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ *
        ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_diracPowVector v hμ f y

/-- **[BDKDE04, (6.12)], p. 12**: `E_{2l} = Γ(m/2 − l)/(2^{2l}π^{m/2+l}) T*_{−m+2l}`, `2l < m`:
`∂^{2l}E_{2l} = (−Δ)ˡE_{2l} = δ`. -/
theorem section_6_1_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (hl : 2 * l < finrank ℝ V) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l]
        ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
            tStar V (-(finrank ℝ V : ℂ) + 2 * l)) = TemperedDistribution.delta (0 : V) :=
  fundamental_even l hl

/-- **[BDKDE04, (6.13)], p. 12**: `E_{2l+1} = −Γ(m/2 − l)/(2^{2l+1}π^{m/2+l+1}) U*_{−m+2l+1}`, `2l +
1 < m`: `∂^{2l+1}E_{2l+1} = δ`, the scalar part, the bivector part vanishing. -/
theorem section_6_1_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-- **[BDKDE04, §6.2], p. 12**: odd `m`, `T*_{−2m−2k−1} ∗ T*_{2k+1} = π^m/(Γ(m + k + 1/2)Γ(−k −
1/2)) δ`, genuine. -/
theorem section_6_2_tt_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    IsTemperedConvolution (tStar V (-2 * finrank ℝ V - 2 * k - 1)) (tStar V (2 * k + 1))
      (((π : ℂ) ^ (finrank ℝ V : ℂ) * (Complex.Gamma (finrank ℝ V + k + 1 / 2))⁻¹ *
        (Complex.Gamma (-k - 1 / 2))⁻¹) • TemperedDistribution.delta (0 : V)) :=
  isTemperedConvolution_tStar_odd_dim hm k

/-- **[BDKDE04, §6.2], p. 13**: odd `m`, `U*_{−2m−2k} ∗ U*_{2k} = π^{m+1}/(Γ(m + k + 1/2)Γ(−k +
1/2)) δ`, the scalar part, genuine. -/
theorem section_6_2_uu_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) (-2 * finrank ℝ V - 2 * k))
      (fun i => uStar V (b i) (2 * k))
      ((-((π : ℂ) ^ ((finrank ℝ V : ℂ) + 1) * (Complex.Gamma (finrank ℝ V + k + 1 / 2))⁻¹ *
        (Complex.Gamma (-k + 1 / 2))⁻¹)) • TemperedDistribution.delta (0 : V)) :=
  isTemperedConvolutionSum_uStar_odd_dim b hm k

/-- **[BDKDE04, (6.14)], p. 13**: odd `m = 2j + 1`, `E_{m+2k} = −Γ(1/2 − k)/(2^{m+2k}π^{1/2+m+k})
U*_{2k}`: `∂^{m+2k}E_{m+2k} = δ`, the scalar part. -/
theorem section_6_2_E_odd_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[j + k] (-∑ i, ∂_{b i}
        ((-(Complex.Gamma (1 / 2 - k) * ((2 : ℂ) ^ (finrank ℝ V + 2 * k) *
          (π : ℂ) ^ ((1 : ℂ) / 2 + finrank ℝ V + k))⁻¹)) • uStar V (b i) (2 * k))) =
      TemperedDistribution.delta (0 : V) :=
  fundamental_odd_dim_uStar b hm k

/-- **[BDKDE04, (6.15)], p. 13**: odd `m = 2j + 1`, `E_{m+2k+1} = Γ(−1/2 −
k)/(2^{m+2k+1}π^{1/2+m+k}) T*_{2k+1}`: `∂^{m+2k+1}E_{m+2k+1} = δ`. -/
theorem section_6_2_E_odd_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * j + 1) (k : ℕ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[j + k + 1]
        ((Complex.Gamma (-1 / 2 - k) * ((2 : ℂ) ^ (finrank ℝ V + 2 * k + 1) *
          (π : ℂ) ^ ((1 : ℂ) / 2 + finrank ℝ V + k))⁻¹) • tStar V (2 * k + 1)) =
      TemperedDistribution.delta (0 : V) :=
  fundamental_odd_dim_tStar hm k

/-- **[BDKDE04, §6.2], p. 13**: `∂ ln r = (2/a_m) U*_{−1}`, `a_m = 2π^{m/2}/Γ(m/2)`, in the
direction `v`: `⟨∂_v ln r, ψ⟩ = −∫ ln|x| ∂_vψ = (2/a_m)⟨⟨U*_{−1}⟩_v, ψ⟩`. -/
theorem section_6_2_dirac_log {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (ψ : 𝓢(V, ℂ)) :
    -∫ x, Complex.log ‖x‖ * (∂_{v} ψ) x =
      (2 / (2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) / Complex.Gamma ((finrank ℝ V : ℂ) / 2))) *
        uStar V v (-1) ψ :=
  neg_integral_log_mul_lineDerivOp v ψ

/-- **[BDKDE04, §6.2], p. 13**: even `m = 2(j + 1)`, `E_m = −1/(2^{m−1}π^{m/2}Γ(m/2)) ln r` (printed
without `π^{m/2}`, `section_6_2_E_m_printed`) is a fundamental solution of `∂^m = (−Δ)^{m/2}`:
`⟨E_m, (−Δ)^{m/2}φ⟩ = φ(0)`. -/
theorem section_6_2_E_m {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (φ : 𝓢(V, ℂ)) :
    -1 / (2 ^ (finrank ℝ V - 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
        Complex.Gamma ((finrank ℝ V : ℂ) / 2)) *
      ∫ x, Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1] φ) x = φ 0 :=
  fundamental_even_dim_m hm φ

/-- **[BDKDE04, Proposition 6.1], (6.17), p. 13**: even `m = 2(j + 1)`, `E_{m+2k} = (p_{2k} ln r +
q) T*_{2k}`, `p_{2k} = (−1/(4π))ᵏ p₀/k!` with `p₀ = −1/(2^{m−1}π^m)` (printed `−1/(2^{m−1}Γ(m/2))`,
`proposition_6_1_printed`), is a fundamental solution of `∂^{m+2k} = (−Δ)^{m/2+k}` for every `q`, in
particular for `q_{2k}` of (6.18): `⟨E_{m+2k}, (−Δ)^{m/2+k}φ⟩ = φ(0)`. -/
theorem proposition_6_1_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) (q : ℂ)
    (φ : 𝓢(V, ℂ)) :
    pEven (finrank ℝ V) k * (radialNormalizer V (2 * k) * ∫ x, (‖x‖ : ℂ) ^ (2 * k : ℂ) *
        Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ) x) +
      q * tStar V (2 * k) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ) = φ 0 :=
  fundamental_even_dim_log hm k q φ

/-- **[BDKDE04, Proposition 6.1], (6.16), p. 13**: even `m = 2(j + 1)`, `E_{m+2k+1} = (p_{2k+1} ln r
+ q) U*_{2k+1}`, `p_{2k+1} = 2(−1/(4π))^{k+1}p₀/k!`, is a fundamental solution of `∂^{m+2k+1}` for
every `q`, the scalar part: `∑ᵢ⟨E_{m+2k+1,i}, ∂ᵢ(−Δ)^{m/2+k}φ⟩ = φ(0)`. -/
theorem proposition_6_1_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) (q : ℂ) (φ : 𝓢(V, ℂ)) :
    pOdd (finrank ℝ V) k * (radialNormalizer V (2 * k + 1 + 1) * ∑ i, ∫ x,
        (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ)) x)) +
      q * ∑ i, uStar V (b i) (2 * k + 1) (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ)) =
        φ 0 :=
  fundamental_even_dim_log_odd b hm k q φ

/-- **[BDKDE04, Proposition 6.1], (6.16), p. 13**: the bivector part of `∂E_{m+2k+1}` vanishes,
`∂_uE_v = ∂_vE_u` for `E = (p ln r + q) U*_{2k+1}`, every `p`, `q`. -/
theorem proposition_6_1_odd_bivector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (k : ℕ) (p q : ℂ) (ψ : 𝓢(V, ℂ)) :
    p * (radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) *
        Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{u} ψ) x)) +
      q * uStar V v (2 * k + 1) (∂_{u} ψ) =
    p * (radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) *
        Complex.log ‖x‖ * (((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{v} ψ) x)) +
      q * uStar V u (2 * k + 1) (∂_{v} ψ) :=
  fundamental_even_dim_log_odd_bivector u v k p q ψ

/-- **[BDKDE04, (6.19)], p. 14**: the closed forms (6.18) satisfy `p_{2k} = p_{2k−1}/(2k)`, `q_{2k}
= (q_{2k−1} − p_{2k−1}/(2k))/(2k)`, `k ≥ 1`. -/
theorem proposition_6_1_recurrence_even (m k : ℕ) :
    pEven m (k + 1) = pOdd m k / (2 * (k + 1 : ℕ)) ∧
      qEven m (k + 1) = (qOdd m k - pOdd m k / (2 * (k + 1 : ℕ))) / (2 * (k + 1 : ℕ)) :=
  pEven_qEven_succ m k

/-- **[BDKDE04, (6.20)], p. 14**: the closed forms (6.18) satisfy `p_{2k+1} = −p_{2k}/(2π)`,
`q_{2k+1} = −(q_{2k} − p_{2k}/(m + 2k))/(2π)`. -/
theorem proposition_6_1_recurrence_odd (m k : ℕ) :
    pOdd m k = -(1 / (2 * π)) * pEven m k ∧
      qOdd m k = -(1 / (2 * π)) * (qEven m k - pEven m k / ((m : ℂ) + 2 * k)) :=
  pOdd_qOdd m k

/-- **[BDKDE04, (6.21)], p. 14**: the condition `C_T/C_U = π^{1/2}(1 + e^{iπμ})/(1 − e^{iπμ}) Γ((m −
μ)/2)/Γ((m − μ + 1)/2)`, cross-multiplied. -/
theorem section_6_3_condition {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : ℂ) :
    fundConstT V μ * (1 - Complex.exp (Complex.I * π * μ)) *
        Complex.Gamma ((finrank ℝ V - μ + 1) / 2) =
      fundConstU V μ * ((π : ℂ) ^ (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * π * μ))) *
        Complex.Gamma ((finrank ℝ V - μ) / 2) :=
  fundConstT_fundConstU_condition μ

/-- **[BDKDE04, §6.3], pp. 14–15**: for `|Re μ| < m`, `∂^μ E_μ = δ`, `E_μ = C_T T*_{−m+μ} + C_U
U*_{−m+μ}`: the scalar part, every convolution genuine. -/
theorem section_6_3_scalar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-- **[BDKDE04, §6.3], p. 14**: for `|Re μ| < m`, the mixed terms of `∂^μ E_μ` are genuine and
cancel. -/
theorem section_6_3_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-- **[BDKDE04, §6.3], p. 15, formally**: `∂^μ E_μ = δ` with the convolutions of Definitions 4.6 and
4.9, for every `μ` with `Γ((m ± μ)/2)`, `Γ((m ± μ + 1)/2)` finite (every `μ ∉ ℕ`, `μ ≠ −m − k`), the
scalar part. -/
theorem section_6_3_formal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-- **[BDKDE04, §6.3], p. 14, formally**: the mixed terms cancel with the convolutions of Definition
4.9. -/
theorem section_6_3_formal_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-- **[BDKDE04, §6.3], p. 15**: the natural powers are included, `μ = 2l`: `C_T = Γ(m/2 −
l)/(2^{2l}π^{m/2+l})`, `C_U = 0`, (6.12). -/
theorem section_6_3_includes_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l : ℕ) :
    fundConstT V (2 * l) = Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹ ∧
      fundConstU V (2 * l) = 0 :=
  fundConst_two_mul l

/-- **[BDKDE04, §6.3], p. 15**: `μ = 2l + 1`: `C_T = 0`, `C_U = −Γ(m/2 − l)/(2^{2l+1}π^{m/2+l+1})`,
(6.13). -/
theorem section_6_3_includes_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l : ℕ) :
    fundConstT V (2 * l + 1) = 0 ∧
      fundConstU V (2 * l + 1) = -(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹) :=
  fundConst_two_mul_add_one l

/-- **[BDKDE04b, §7.4], p. 15**: `E_{−m−2l} = ∂^{m+2l}δ = (−Δ)^{m/2+l}δ` lies in the `T*` family:
`T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡδ`. -/
theorem section_7_4_tStar_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (φ : 𝓢(V, ℂ)) :
    tStar V (-(finrank ℝ V : ℂ) - 2 * l) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) :=
  tStar_neg_finrank_sub_two_mul l φ

/-- **[BDKDE04b, §7.4], p. 15**: `∂(−Δ)ˡδ` lies in the `U*` family: `⟨U*_{−m−2l−1}⟩_v =
π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂_v(−Δ)ˡδ`, up to the sign of the pairing. -/
theorem section_7_4_uStar_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} φ)) 0) :=
  uStar_neg_finrank_sub_two_mul_sub_one l v φ

/-- **Erratum to [BDKDE04b, Remark 4.4 (ii)], p. 8**, as printed: `J^λ[I^μ[f]] = I^{λ+μ}[f]` fails;
the composition is `J^{λ+μ}` (`remark_4_4_ii_b`): at `λ = μ = 1/4` the odd kernel `J_{1/2}` vanishes
on the radial bump where `R_{1/2}` does not. -/
theorem remark_4_4_ii_b_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) :
    ¬ ∀ a b : ℂ, a.re < finrank ℝ V → b.re < finrank ℝ V → (a + b).re < finrank ℝ V →
      IsTemperedConvolution (rieszKernelJ V v a) (rieszKernel V b) (rieszKernel V (a + b)) :=
  rieszKernelJ_rieszKernel_printed v

/-- **Erratum to [BDKDE04b, §6 (ii)], p. 11**, as printed: `iω T*_{−λ−m} = −iλ/(2π) U*_{−λ−m}` fails
at `λ = −1`. -/
theorem section_6_mult_ii_t_b_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {v : V} (hv : v ≠ 0) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (iomegaStar V v) (tStar V (-s - finrank ℝ V))
      ((-Complex.I * s / (2 * π)) • uStar V v (-s - finrank ℝ V)) :=
  iomega_tStar_printed hv

/-- **Erratum to [BDKDE04b, §6 (ii)], p. 11**, as printed: `iω U*_{−λ−m} = −iT*_{−λ−m}` fails at `λ
= −1`. -/
theorem section_6_mult_ii_u_b_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProductSum (fun i => iomegaStar V (b i))
      (fun i => uStar V (b i) (-s - finrank ℝ V)) (Complex.I • tStar V (-s - finrank ℝ V)) :=
  iomega_uStar_printed b

/-- **Erratum to [BDKDE04b, §6 (iv)], p. 11**, as printed: `r T*_{−λ−m} = −λ/(2π) T*_{−λ−m+1}` fails
at `λ = −1`. -/
theorem section_6_mult_iv_t_b_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (rStar V) (tStar V (-s - finrank ℝ V))
      ((-s / (2 * π)) • tStar V (-s - finrank ℝ V + 1)) :=
  r_tStar_printed

/-- **Erratum to [BDKDE04b, §6 (iv)], p. 11**, as printed: `r U*_{−λ−m} = (1 − λ)/(2π) U*_{−λ−m+1}`
fails at `λ = −1`. -/
theorem section_6_mult_iv_u_b_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {v : V} (hv : v ≠ 0) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (rStar V) (uStar V v (-s - finrank ℝ V))
      (((1 - s) / (2 * π)) • uStar V v (-s - finrank ℝ V + 1)) :=
  r_uStar_printed hv

/-- **Erratum to [BDKDE04b, §6, the operators in the families (iii)], p. 11**, as printed: `Δδ =
4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2}` fails; the sign is `−`. -/
theorem section_6_laplace_delta_b_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    Δ (TemperedDistribution.delta (0 : V)) ≠
      ((4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1) : ℝ) : ℂ) •
        tStar V (-(finrank ℝ V : ℂ) - 2) :=
  laplacian_delta_printed

/-- **Erratum to [BDKDE04, §6.2], p. 13**, as printed: `E_m = −1/(2^{m−1}Γ(m/2)) ln r` is not a
fundamental solution of `∂^m`, `m = 2(j + 1)`; the constant is `−1/(2^{m−1}π^{m/2}Γ(m/2))`
(`section_6_2_E_m`): the printed one gives `π^{m/2}δ`. -/
theorem section_6_2_E_m_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) :
    ¬ ∀ φ : 𝓢(V, ℂ), -1 / (2 ^ (finrank ℝ V - 1) * Complex.Gamma ((finrank ℝ V : ℂ) / 2)) *
      ∫ x, Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1] φ) x = φ 0 :=
  fundamental_even_dim_m_printed hm

/-- **Erratum to [BDKDE04, Proposition 6.1], p. 13**, as printed: with `p₀ = −1/(2^{m−1}Γ(m/2))`,
`E_{m+2} = (p₂ ln r + q) T*_2` is not a fundamental solution of `∂^{m+2}`; `p₀ = −1/(2^{m−1}π^m)`
(`proposition_6_1_even`): in dimension `m = 2` the printed one gives `π²δ`. -/
theorem proposition_6_1_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (hm : finrank ℝ V = 2) (q : ℂ) :
    ¬ ∀ φ : 𝓢(V, ℂ), (-1 / (4 * π)) ^ 1 * pZeroPrinted (finrank ℝ V) / (Nat.factorial 1) *
        (radialNormalizer V (2 * ((1 : ℕ) : ℂ)) * ∫ x, (‖x‖ : ℂ) ^ (2 * ((1 : ℕ) : ℂ)) *
          Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[1 + 1 + 0] φ) x) +
      q * tStar V (2 * ((1 : ℕ) : ℂ)) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[1 + 1 + 0] φ) = φ 0 :=
  fundamental_even_dim_log_printed hm q

/-- **[BDKDE04] as cited by [BDeS05, §4.3]**: `T*_{−m−μ} ∗ U*_{−m} = π^{m/2}Γ((m + μ + 1)/2)/(Γ((m +
1)/2)Γ((m + μ)/2)) U*_{−m−μ}`, genuine for `Re μ > −m`. -/
theorem bdes05_tu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {μ : ℂ} (v : V) (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolution (uStar V v (-finrank ℝ V)) (tStar V (-finrank ℝ V - μ))
      (((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma ((finrank ℝ V + μ + 1) / 2) *
        (Complex.Gamma ((finrank ℝ V + 1) / 2))⁻¹ * (Complex.Gamma ((finrank ℝ V + μ) / 2))⁻¹) •
          uStar V v (-finrank ℝ V - μ)) :=
  isTemperedConvolution_uStar_neg_finrank_tStar v hμ

/-- **[BDKDE04] as cited by [BDeS05, §4.3]**: `U*_{−m} ∗ U*_{−m−μ} = π^{m/2+1}Γ((m + μ)/2)/(Γ((m +
1)/2)Γ((m + μ + 1)/2)) T*_{−m−μ}`, the scalar part, genuine for `Re μ > −m`. -/
theorem bdes05_uu {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {μ : ℂ}
    (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) (-finrank ℝ V))
      (fun i => uStar V (b i) (-finrank ℝ V - μ))
      ((-((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) * Complex.Gamma ((finrank ℝ V + μ) / 2) *
        (Complex.Gamma ((finrank ℝ V + 1) / 2))⁻¹ *
          (Complex.Gamma ((finrank ℝ V + μ + 1) / 2))⁻¹)) • tStar V (-finrank ℝ V - μ)) :=
  isTemperedConvolutionSum_uStar_neg_finrank_uStar b hμ

/-- **[BDKDE04] as cited by [BDeS05, Table 1, row 10]**: `(−Δ)^μ = c_μ T*_{−m−2μ} ∗`, `c_μ =
2^{2μ}Γ(m/2 + μ)/π^{m/2−μ}`, symbol `(2π|ξ|)^{2μ}`, `Re 2μ > −m`. -/
theorem bdes05_neg_laplacian_pow {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < (2 * μ).re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (powConstA V (2 * μ) • tStar V (-finrank ℝ V - 2 * μ)) f y =
      𝓕⁻ (fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ (2 * μ) * 𝓕 f ξ) y :=
  temperedConvolve_negLaplacianPow hμ f y

/-- **[BDKDE04] as cited by [BDeS05, §4.3, Table 1, row 11]**: `𝓗∂^μ = z⁻_μ a_μ T*_{−m−μ} ∗ − z⁺_μ
b_μ U*_{−m−μ} ∗`, the scalar part `−∑ᵢ 𝓗ᵢ ∗ (∂^μ)ᵢ`. -/
theorem bdes05_hilbert_dirac_pow_scalar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {μ : ℂ}
    (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i))
      (fun i => diracPowVector V (b i) μ)
      ((-(zMinus μ * powConstA V μ)) • tStar V (-finrank ℝ V - μ)) :=
  isTemperedConvolutionSum_hilbertKernelStar_diracPowVector b hμ

/-- **[BDKDE04] as cited by [BDeS05, §4.3, Table 1, row 11]**: the vector part of `𝓗∂^μ`, `𝓗_v ∗
(z⁺_μ a_μ T*_{−m−μ}) = −z⁺_μ b_μ ⟨U*_{−m−μ}⟩_v`. -/
theorem bdes05_hilbert_dirac_pow_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolution (hilbertKernelStar V v) (diracPowScalar V μ)
      ((-(zPlus μ * powConstB V μ)) • uStar V v (-finrank ℝ V - μ)) :=
  isTemperedConvolution_hilbertKernelStar_diracPowScalar v hμ

end CliffordAnalysis.BDKDE04
