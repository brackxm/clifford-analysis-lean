/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HarmonicSphericalMeans
public import CliffordAnalysis.Hardy.HilbertDiracBoundary

/-!
# [BDeS04c]: Convolution kernels in Clifford analysis

F. Brackx and H. De Schepper, "Convolution kernels in Clifford Analysis," in T. E. Simos and
Ch. Tsitouras (eds.), *ICNAAM 2004, International Conference on Numerical Analysis and Applied
Mathematics 2004, Extended Abstracts*, Wiley-VCH, Weinheim, 2004, 486–489 (Zbl 1087.30044; no DOI is
recorded; the data from zbMATH, Crossref listing none).  Read in a scan of the print, whose pages
486–489 are cited.  §1, p. 486: introduction — multipliers, the Hilbert transform of the line and the
Riesz transforms.  §2, p. 487: Clifford analysis, the spherical monogenics, `ωP_p + P_pω =
−2(p + 1)S_{p+1}`.  §3, pp. 487–488: `T*_λ`, `U*_λ`, the Riesz potentials `𝒫^γ_T`, `𝒫^γ_U` and their
symbols, the Hilbert kernel, the Hilbert–Dirac kernels `𝓗∂ᵖ` and their symbols with the estimate.
§4, pp. 488–489: `T*_{λ,p}`, `U*_{λ,p}` and their Fourier transforms, `V_{λ,p}`, `W_{λ,p}`, the
principal value kernels `Pv P_p(ω)/r^m`, `Pv ωP_p(ω)/r^m`, `Pv P_p(ω)ω/r^m`, `Pv ωP_p(ω)ω/r^m`, their
homogeneity and cancellation, and the decompositions of `Pv S_{p+1}(ω)/r^m` and `Pv ωS_p(ω)/r^m`.

The longer journal version, F. Brackx and H. De Schepper, "Convolution kernels in Clifford analysis:
Old and new," *Mathematical Methods in the Applied Sciences* 28(18), 2005, 2173–2182,
doi:10.1002/mma.652 (Zbl 1087.30043; received 15 November 2004), cited as **[BDeS04cb]**, read in the
publisher's PDF (10 pp., text layer and page images), whose printed pages are cited, is the same paper
expanded: §1, pp. 2173–2175: multipliers, principal value kernels, Horváth's kernels `Pv S_k(ω)/r^m`
and their Fourier transforms.  §2, pp. 2175–2176: Clifford analysis.  §3, pp. 2176–2177: `T_{λ,p}` through
`Σ⁰_p`, its residues and normalization `T*_{λ,p}`, `U`, `V`, `W`, and the kernels of `∂`, `−Δ`, `H`,
`H∂`.  §4, pp. 2177–2180: the means `Ξ⁰`, `Ξ¹` of spherical harmonics, Lemmas 4.1–4.2, Propositions
4.3–4.6, the distributions `Y_{λ,p+1}`, `Z_{λ,p+1}` and Theorem 4.7.  §5, pp. 2180–2182: the six
principal value kernels, Theorem 5.1, the Fourier symbols of `T`, `U`, `V`, `W`, `Y` and Proposition
5.2 for `Z`; its results not in [BDeS04c] are stated here with the suffix `_b`, cited by its pages.

The papers' results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting is that of `Literature/BrackxEtAl2003ConvolutionOperators.lean`
([BDS03]) for the spherical monogenics and their principal values (real test functions `φ` on
`EuclideanPoint m`, smooth with compact support, `P_p = ∑ₖ Pₖeₖ` vector valued, homogeneous and left
and right monogenic, `P_p = ∂S_{p+1}` through `Pₖ = ∂ₖS`, Clifford-valued quantities read through every
linear functional `ℓ` of `R_{0,m}`), of `Literature/BrackxDeSchepper2005HilbertDirac.lean` ([BDeS05]) for
`T*_λ`, `U*_λ` (`tStar`, `uStar`, a direction `v` for `U*`) and the Hilbert–Dirac kernels, and of
`Literature/BrackxEtAl2006FourierSpectra.lean` ([BDKD06]) for `T*_{λ,p}`, `U*_{λ,p}`; the Fourier
transform is mathlib's `𝓕φ(ξ) = ∫ e^{−2πi⟨x, ξ⟩}φ(x) dx` (the papers do not fix one; [BDeS04cb]'s
symbols and Horváth's formula hold for it).  "`F[Pv Ω(ω)/r^m] = σ`" is `HasPrincipalValueFourier m Ω σ`:
the principal value on test functions extends to a tempered `K` with `⟨K, 𝓕ψ⟩ = ∫ σ(ξ/|ξ|)ψ(ξ) dξ`.

Where the formal statement departs from the papers:

* Clifford-valued distributions are stated through every functional `ℓ` or in coordinates, the
  Fourier symbols of the Clifford kernels through `ℓ` (`P_p(η)`, `ηP_p(η)`, … read by `ℓ`); principal
  values as limits `lim_{ε→0⁺} ∫_{|x|>ε}` on real test functions, for `p ≥ 1` where `Γ(p/2)` occurs;
* [BDeS04c, §1]: the Hilbert transform of the line is stated on a one-dimensional `V`, the symbol
  `−i sgn y` as `−i⟨ξ, v⟩/|ξ|`, `|v| = 1`; `Pv(1/x)` as `U*_{−1}` (`section_1_riesz_pv` at `m = 1`); the
  printed `H[f] = Pv(1/x) ∗ f` with `F[H[f]] = −i sgn y F[f]` is refuted (`section_1_hilbert_printed`),
  the transform with that symbol being `(1/π)Pv(1/x) ∗ f`; the Riesz kernels `Γ((m+1)/2)/π^{(m+1)/2}
  xⱼ/r^{m+1}` are principal values;
* [BDeS04c, §3]: the estimate `|∂^s_yα(y)| ≤ A_s(1 + |y|)ᵖ`, "for all `s ∈ ℕ`", holds for `s = 0`
  (`section_3_estimate`) and fails for `s = 2`, `α = 2π|y|` (`section_3_estimate_printed`), stated with
  the second derivative in a direction `v` at the points `tu`, `u ⊥ v`; the printed `2π^{2k+1}T_{2k+1}`,
  `i2π^{2k}U_{2k}` are read as written (`2·π^{2k+1}`), refuted at `k = 1` and `k = 0`;
* [BDeS04c, §4] and [BDeS04cb, §§3, 5]: `T*_{λ,p}`, `U*_{λ,p}` are [BDKD06]'s, their normalization
  stated for real `λ` (complex `λ` in [BDKD06]); the homogeneity of the kernels `Ω(ω)/r^m` is stated
  pointwise; "the `ℝ ⊕ ℝ^{(2)}`-valued distributions `U`, `V`" is commentary, not stated beyond
  `U_{−m−p,p} + V_{−m−p,p}` being scalar (`section_4_decomposition`);
* [BDeS04cb, §1]: the convolution operator printed as `lim ∫_{ℝ^m∖B(0,ε)} K(ω − ξ)/|x − y|^m f(y) dV(y)`
  is read as `lim ∫_{|x−y|>ε} K((x − y)/|x − y|)/|x − y|^m f(y) dV(y)` (as in [BDS03, §6]);
* [BDeS04cb, §4]: the printed definition `Ξ¹_{2k+1}[φ] = (1/a_m)∫ ωS_{2k}(ω)φ dS` is read with
  `S_{2k+1}`, a misprint; Propositions 4.3–4.6 are stated times `a_m` (the means `rᵉM_w[φ]`), 4.5–4.6 in
  the coordinate `j`, (iv) for every `l` (both sides vanish for `l < k`), with `P = ∂S`
  monogenic for 4.5–4.6; Lemma 4.1 (i) and Lemma 4.2 for a solid harmonic `Q`, `S` on any Euclidean `V`
  and a direction `v`, Lemma 4.1 (ii)–(iii) through `ℓ`; Lemma 4.2 (ii) is stated with
  `∂^{2l−2p−1}δ` for the printed `∂^{2l−2p}δ` and `l > p` for the printed `l ≥ p` (whose `l = p` is the
  second case), the printed form refuted (`lemma_4_2_ii_b_printed`);
* [BDeS04cb, Theorem 4.7]: `Y_{λ,p+1}`, `Z_{λ,p+1}` for real `λ`, defined through `Ξ⁰_{p+1}`, `Ξ¹_{p+1}`
  as `⟨Fp r₊^{λ+m+p_e}, r^{p%2}M_w[φ]⟩`; the text's references "Theorem 4.5" (p. 2180) are to Theorem
  4.7, and `Z_{−m−p−1,p+1} = Pv[(ωS_p(ω))/r^m]` there reads `S_{p+1}`; slips, not refuted;
* [BDeS04cb, §5]: the cancellation of `Pv ωS_{p+1}(ω)/r^m` and Theorem 5.1 (ii) for `p ≥ 1`, Theorem
  5.1 (i) for `p + m ≥ 2`; `Y_{−m−p−1,p+1} = Pv S_{p+1}(ω)/r^m` through its finite part; "one may
  readily check" that Theorem 5.1 (i) gives the same symbol is `section_5_fourier_Y_b` itself.

Not stated: the background the papers cite — the boundedness on `L²(ℝ^m)` of a translation-invariant
operator with bounded multiplier, of the singular integral operators and of `H∂ᵖ` between Sobolev
spaces; the equivalence of the homogeneity of `K` and of its multiplier; the definitions of `R_{0,m}`,
the Dirac operator, monogenicity, the spherical means `Σ⁰_p`, the distributions and normalizations
(the libraries' definitions), the spherical-coordinate form `∂ = ω∂_r + ∂_ω/r` (restated from [BDS03]);
the commentary of the conclusions.

The section *Errata* states, for the papers' errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDeS04c]'s reference key: `references.md` points here and records how the papers were
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

open ClassicalAnalysis

namespace CliffordAnalysis.BDeS04c

/-! ### [BDeS04c, §1], p. 486, and [BDeS04cb, §1], pp. 2173–2175 -/

/-- **[BDeS04c, §1], p. 486**: the Hilbert transform of the line `H[f] = (1/π) Pv(1/x) ∗ f` has the
symbol `−i sgn y`: for `dim V = 1`, `|v| = 1`, `(1/π)U*_{−1} ∗ f = 𝓕⁻[−i⟨ξ, v⟩/|ξ| 𝓕f]` (the printed
form without `1/π` is `section_1_hilbert_printed`). -/
theorem section_1_hilbert {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (hV : finrank ℝ V = 1) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (((1 / π : ℝ) : ℂ) • uStar V v (-1)) f y =
      𝓕⁻ (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_hilbert_line hV v f y

/-- **[BDeS04c, §1], p. 486**, and **[BDeS04cb, §1], p. 2174**: the Riesz transforms
`R_v[f] = Γ((m + 1)/2)/π^{(m+1)/2} Pv ⟨x, v⟩/r^{m+1} ∗ f` have the symbols `−i⟨ξ, v⟩/|ξ|`. -/
theorem section_1_riesz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (((Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y =
      𝓕⁻ (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_riesz v f y

/-- **[BDeS04c, §1], p. 486**: the kernels are principal values, `U*_{−m} = Pv ω/r^m` in each
coordinate (`Pv 1/x` for `m = 1`). -/
theorem section_1_riesz_pv {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ))
        (testSchwartz hφ hcs))) :=
  tendsto_principalValue_uStar hm hφ hcs j

/-- **[BDeS04c, §1], p. 486**, and **[BDeS04cb, §1], p. 2174**: the kernel `K(x) = Ω(ω)/r^m` is
homogeneous of degree `−m`. -/
theorem section_1_homogeneous {m : ℕ} (Ω : EuclideanPoint m → ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanPoint m) :
    euclideanNorm (t • x) ^ (-(m : ℝ)) * Ω ((euclideanNorm (t • x))⁻¹ • (t • x)) =
      t ^ (-(m : ℝ)) * (euclideanNorm x ^ (-(m : ℝ)) * Ω ((euclideanNorm x)⁻¹ • x)) :=
  principalValue_kernel_homogeneous Ω ht x

/-- **[BDeS04cb, §1], p. 2174**: Horváth's kernels satisfy the cancellation condition,
`∫_{S^{m−1}} S_k(ω) dσ = 0` for a spherical harmonic of degree `k ≥ 1`. -/
theorem section_1_cancellation_b {m k : ℕ} (hk : 1 ≤ k) {S : EuclideanPoint m → ℝ}
    (hS : ContDiff ℝ ∞ S) (hh : ∀ (t : ℝ) x, S (t • x) = t ^ k * S x) (hΔ : hessianTrace S = 0) :
    ∫ u, S (euclideanSpaceEquiv m u) ∂sphereMeasure m = 0 :=
  integral_sphere_eq_zero_of_harmonic hS hh hΔ hk

/-- **[BDeS04cb, §1], p. 2174** (Horváth): `F[Pv S_k(ω)/r^m] = i^{−k}π^{m/2}Γ(k/2)/Γ((m + k)/2)
S_k(ξ/|ξ|)`, `k ≥ 1`. -/
theorem section_1_horvath_b {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) {S : EuclideanPoint m → ℝ}
    (hS : ContDiff ℝ ∞ S) (hh : ∀ (t : ℝ) x, S (t • x) = t ^ k * S x) (hΔ : hessianTrace S = 0) :
    HasPrincipalValueFourier m S fun x => (-Complex.I) ^ k *
      ((π ^ ((m : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) / Real.Gamma (((m : ℝ) + k) / 2) : ℝ) : ℂ) *
        S x :=
  hasPrincipalValueFourier_harmonic hm hk hS hh hΔ

/-! ### [BDeS04c, §2], p. 487, and [BDeS04cb, §2], pp. 2175–2176 -/

/-- **[BDeS04c, §2], p. 487**: for a vector `x`, `x² = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeS04c, §2], p. 487**: `eᵢeⱼ + eⱼeᵢ = −2δᵢⱼ`, for vectors `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDeS04c, §2], p. 487**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDeS04c, §2], p. 487**: the Dirac operator factorizes the Laplace operator, `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeS04c, §2], p. 487**: for `P_p = ∂S_{p+1}`, `ωP_p(ω) + P_p(ω)ω = −2(p + 1)S_{p+1}(ω)`, here at
every point `x`. -/
theorem section_2_scalar {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • euclideanCliffordGenerator k) +
        (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-2 * ((p : ℝ) + 1) * S x) • (1 : EuclideanCliffordAlgebra m) :=
  IsVectorMonogenicHomogeneous.position_mul_add_mul_position hS hSs hSh x

/-! ### [BDeS04c, §3], pp. 487–488, and [BDeS04cb, §3], pp. 2176–2177 -/

/-- **[BDeS04c, §3], p. 487**: `T*_λ = π^{(λ+m)/2}T_λ/Γ((λ+m)/2)` for real `λ ≠ −m − 2l`. -/
theorem section_3_normalization_T {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) :
    tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) s * (radialFinitePart m s φ : ℂ) :=
  tStar_testSchwartz_eq_radialFinitePart hm hφ hcs hs

/-- **[BDeS04c, §3], p. 487**: `U*_λ = π^{(λ+m+1)/2}U_λ/Γ((λ+m+1)/2)` for real `λ ≠ −m − 2l − 1`,
in each coordinate. -/
theorem section_3_normalization_U {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l - 1) :
    uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 1) * (radialFinitePartCoord m j s φ : ℂ) :=
  uStar_testSchwartz_eq_radialFinitePartCoord hm hφ hcs j hs

/-- **[BDeS04c, §3], p. 487**: `T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡδ`. -/
theorem section_3_exceptional_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (l : ℕ)
    (φ : 𝓢(V, ℂ)) :
    tStar V (-(finrank ℝ V : ℂ) - 2 * l) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) :=
  tStar_neg_finrank_sub_two_mul l φ

/-- **[BDeS04c, §3], p. 487**: `U*_{−m−2l−1} = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂^{2l+1}δ`, in the
direction `v`, `⟨∂^{2l+1}δ, φ⟩_v = −((−Δ)ˡ∂_vφ)(0)`. -/
theorem section_3_exceptional_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (l : ℕ) (v : V)
    (φ : 𝓢(V, ℂ)) :
    uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} φ)) 0) :=
  uStar_neg_finrank_sub_two_mul_sub_one l v φ

/-- **[BDeS04c, §3], p. 487**: `λ ↦ T*_λ`, `λ ↦ U*_λ` are entire mappings into `𝓢'(ℝ^m)`. -/
theorem section_3_entire {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun s => tStar V s φ) ∧ Differentiable ℂ (fun s => uStar V v s φ) :=
  ⟨differentiable_tStar φ, differentiable_uStar v φ⟩

/-- **[BDeS04c, §3], p. 488**: the symbol of the Riesz potential of the first kind
`𝒫^γ_T = T*_{γ−m} ∗`, `F[T*_{γ−m}] = T*_{−γ}`, here `F[T*_s] = T*_{−s−m}`. -/
theorem section_3_riesz_potential_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (s : ℂ) :
    𝓕 (tStar V s) = tStar V (-s - finrank ℝ V) :=
  fourier_tStar s

/-- **[BDeS04c, §3], p. 488**: the symbol of the Riesz potential of the second kind
`𝒫^γ_U = U*_{γ−m} ∗`, `F[U*_{γ−m}] = −iU*_{−γ}`, here `F[U*_s] = −iU*_{−s−m}`, in the direction `v`. -/
theorem section_3_riesz_potential_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (s : ℂ) :
    𝓕 (uStar V v s) = (-Complex.I) • uStar V v (-s - finrank ℝ V) :=
  fourier_uStar v s

/-- **[BDeS04c, §3], p. 488**: the Hilbert kernel `𝓗 = (2/a_{m+1}) Pv ω̄/r^m = −(2/a_{m+1})U_{−m} =
−Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`, in coordinates. -/
theorem section_3_hilbert_kernel {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ)) φ =
      -(Real.Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
        normalizedRadialUCoord m j (-(m : ℝ)) φ :=
  hilbertKernel_eq_normalizedRadialUCoord j φ

/-- **[BDeS04c, §3], p. 488**: the multiplier `iU₀ = iω` of the Hilbert transform: `H[f] = 𝓗 ∗ f`,
`𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`, is `𝓕⁻[i⟨ξ, v⟩/|ξ| 𝓕f]` in the direction `v`. -/
theorem section_3_hilbert_symbol {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y =
      𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_uStar_neg_finrank v f y

/-- **[BDeS04c, §3], p. 488**: `H[f] = 𝓗 ∗ f = (2/a_{m+1}) Pv ω̄/r^m ∗ f` exists, for a
Clifford-valued test function `f`. -/
theorem section_3_hilbert_transform {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv m (hilbertTransform m f x))) :=
  tendsto_hilbertTransform hm hf hfc x

/-- **[BDeS04c, §3], p. 488**: `𝓗∂^{2k+1} = ∂^{2k+1}𝓗 = 2(2π)^{k+1}/a_{m+1} (m + 1)(m + 3)⋯(m + 2k − 1)
T*_{−m−2k−1}`. -/
theorem section_3_hilbert_dirac_odd {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ℕ) :
    (-1) ^ k * ∑ j, 2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (coordDeriv j (hessianTrace^[k] φ)) =
      2 * (2 * π) ^ (k + 1) / (sphereMeasure (m + 1)).real univ *
        (∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
          normalizedRadialT m (-(m : ℝ) - 2 * k - 1) φ :=
  hilbertDirac_odd hm hφ hcs k

/-- **[BDeS04c, §3], p. 488**, corrected: `𝓗∂^{2k} = ∂^{2k}𝓗 = −2(2π)ᵏ/a_{m+1} (m + 1)(m + 3)⋯
(m + 2k − 1) U*_{−m−2k}`, printed `U*_{−m−2k−1}` (`section_3_hilbert_dirac_even_printed`). -/
theorem section_3_hilbert_dirac_even {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) (k : ℕ) :
    (-1) ^ k * (2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (hessianTrace^[k] φ)) =
      -(2 * (2 * π) ^ k / (sphereMeasure (m + 1)).real univ *
        (∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
          normalizedRadialUCoord m j (-(m : ℝ) - 2 * k) φ) :=
  hilbertDirac_even hm hφ hcs j k

/-- **[BDeS04c, §3], p. 488**, corrected: the symbol of `𝓗∂^{2k+1}` is `(2π)^{2k+1}T_{2k+1} =
(2πρ)^{2k+1}`, printed `2π^{2k+1}T_{2k+1}` (`section_3_symbol_odd_printed`). -/
theorem section_3_symbol_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (k : ℕ)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((2 * π * Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 1))
        ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
      𝓕⁻ (fun ξ => (((2 * π * ‖ξ‖) ^ (2 * k + 1) : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_hilbertDirac_neg_laplacian_iterate k f y

/-- **[BDeS04c, §3], p. 488**, corrected: the symbol of `𝓗∂^{2k}` is `i(2π)^{2k}U_{2k} = iω(2πρ)^{2k}`,
in the direction `v`, printed `i2π^{2k}U_{2k}` (`section_3_symbol_even_printed`). -/
theorem section_3_symbol_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (k : ℕ)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ)))
        ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
      𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_hilbertKernel_neg_laplacian_iterate v k f y

/-- **[BDeS04c, §3], p. 488**, the estimate at `s = 0`: the multipliers `(2πρ)ᵖ` and `iω(2πρ)ᵖ` of `𝓗∂ᵖ`
satisfy `|α(y)| ≤ (2π)ᵖ(1 + |y|)ᵖ` (in a unit direction `v`); for `s ≥ 1` the printed estimate fails
(`section_3_estimate_printed`). -/
theorem section_3_estimate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : V}
    (hv : ‖v‖ = 1) (p : ℕ) (y : V) :
    |(2 * π * ‖y‖) ^ p| ≤ (2 * π) ^ p * (1 + ‖y‖) ^ p ∧
      |⟪y, v⟫_ℝ / ‖y‖ * (2 * π * ‖y‖) ^ p| ≤ (2 * π) ^ p * (1 + ‖y‖) ^ p :=
  abs_hilbertDirac_symbol_le hv p y

/-- **[BDeS04cb, §3], p. 2177**, corrected: the Dirac operator `∂[f] = −2Γ(m/2 + 1)/π^{m/2} U*_{−m−1} ∗ f`
(`−2πΓ(m/2 + 1)/π^{m/2+1}`), in the direction `v`, printed with `π^{m/2−1}`
(`section_3_dirac_b_printed`). -/
theorem section_3_dirac_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (((-(2 * π * Real.Gamma (finrank ℝ V / 2 + 1) /
      π ^ ((finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ) - 1)) f y =
      ∂_{v} f y :=
  temperedConvolve_uStar_neg_finrank_sub_one v f y

/-- **[BDeS04cb, §3], p. 2177**: the Laplace operator `(−Δ)[f] = 4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2} ∗ f`. -/
theorem section_3_laplace_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (f : 𝓢(V, ℂ))
    (y : V) :
    temperedConvolve ((((4 * Real.Gamma (finrank ℝ V / 2 + 1) /
      π ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 2)) f y =
      -(Δ f) y :=
  temperedConvolve_tStar_neg_finrank_sub_two f y

/-- **[BDeS04cb, §3], p. 2177**: the Hilbert–Dirac operator `H∂[f] = (−Δ)^{1/2}[f] =
2Γ((m + 1)/2)/π^{(m−1)/2} T*_{−m−1} ∗ f`, with the symbol `2πρ`. -/
theorem section_3_hilbert_dirac_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (f : 𝓢(V, ℂ))
    (y : V) :
    temperedConvolve ((((2 * π * Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 1)) f y =
      𝓕⁻ (fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_tStar_neg_finrank_sub_one f y

/-- **[BDeS04cb, §3], p. 2176**: at `λ = −m − p_e − 2l − 1` (`n` odd) the residue of `T_{λ,p}`
vanishes, coordinate `k`. -/
theorem section_3_residue_odd_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) (𝓝 0) :=
  hP.residue_case_A hφ hcs hm k l

/-- **[BDeS04cb, §3], p. 2176**: the spherical monogenic removes the residues at
`λ = −m − p_e − 2l` for `l < p − p_e/2`. -/
theorem section_3_residue_removable_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {l : ℕ}
    (hl : p / 2 + l < p) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) (𝓝 0) :=
  hP.residue_case_B_eq_zero hb hφ hcs hm k hl

/-- **[BDeS04cb, §3], p. 2176**: the remaining genuine simple poles of `T_{λ,p}` are at
`λ = −m − 2p − 2l`, coordinate `k`. -/
theorem section_3_poles_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - 2 * p - 2 * l)) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p - 2 * l))
      (𝓝 ((radialResidueCoeff m (p + l) *
        hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ)) :=
  hP.residue_pole hφ hcs hm k l

/-! ### [BDeS04c, §4], pp. 488–489, and [BDeS04cb, §§3, 5] -/

/-- **[BDeS04c, §4], p. 488**, and **[BDeS04cb, §3], p. 2177**: `T*_{λ,p} =
π^{(λ+m)/2+p}T_{λ,p}/Γ((λ+m)/2+p)` for real `λ ≠ −m − 2p − 2l`, coordinate `bₖ`. -/
theorem section_4_normalization {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_of_ne hb hφ hcs hm k hs

/-- **[BDeS04cb, §3], p. 2177**: `T*_{−m−2p−2l,p} = (−1)ˡ l! π^{m/2−l}/(2^{2p+2l}(p + l)!
Γ(m/2 + p + l)) P_pΔ^{p+l}δ`, coordinate `bₖ`. -/
theorem section_3_exceptional_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((π ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_exceptional hb hφ hcs hm k l

/-- **[BDeS04cb, §3], p. 2177**: `λ ↦ T*_{λ,p}` is an entire mapping into `𝓢'(ℝ^m)`, on each Schwartz
function, coordinate `bₖ`. -/
theorem section_3_entire_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (k : ι)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Differentiable ℂ (fun s => sphericalTStarCoord m p P k s φ) :=
  hP.differentiable_sphericalTStarCoord hb hm k φ

/-- **[BDeS04c, §4], p. 488**: `F[T*_{λ,p}] = i^{−p}T*_{−λ−m−2p,p}` for all `(λ, p) ∈ ℂ × ℕ₀`,
coordinate `bₖ`. -/
theorem section_4_fourier_T {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (k : ι) (s : ℂ) :
    𝓕 (sphericalTStarCoord m p P k s) =
      ((-Complex.I) ^ p) • sphericalTStarCoord m p P k (-s - m - 2 * p) :=
  hP.fourier_sphericalTStarCoord hb hm k s

/-- **[BDeS04c, §4], p. 488**: `F[U*_{λ,p}] = i^{−p−1}U*_{−λ−m−2p,p}`, every coordinate `ℓ`. -/
theorem section_4_fourier_U {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) :
    𝓕 (sphericalUStarCoord m p P b ℓ s) =
      ((-Complex.I) ^ (p + 1)) • sphericalUStarCoord m p P b ℓ (-s - m - 2 * p) :=
  hP.fourier_sphericalUStarCoord hb hm ℓ s

/-- **[BDeS04c, §4], p. 488**: `T_{−m−p,p} = Fp (1/r^m)P_p(ω) = Pv P_p(ω)/r^m`, `p ≥ 1`, read through
every functional `ℓ`. -/
theorem section_4_T {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicT_principalValue hp hm hφ hcs ℓ

/-- **[BDeS04c, §4], p. 488**: `U_{−m−p,p} = Fp (1/r^m)ωP_p(ω) = Pv ωP_p(ω)/r^m`, read through every
functional. -/
theorem section_4_U {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
            ∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicU_principalValue hm hpm hφ hcs ℓ

/-- **[BDeS04c, §4], p. 488**: `V_{−m−p,p} = Fp (1/r^m)P_p(ω)ω = Pv P_p(ω)ω/r^m`, read through every
functional. -/
theorem section_4_V {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicV_principalValue hm hpm hφ hcs ℓ

/-- **[BDeS04c, §4], p. 488**: `W_{−m−p,p} = Fp (1/r^m)ωP_p(ω)ω = Pv ωP_p(ω)ω/r^m`, `p ≥ 1`, read
through every functional. -/
theorem section_4_W {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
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

/-- **[BDeS04c, §4], p. 488**, and **[BDeS04cb, §5], p. 2180**: the cancellation condition
`∫_{S^{m−1}} Ω(ω) dσ = 0` for `Ω = P_p(ω)` (`p ≥ 1`), `ωP_p(ω)`, `P_p(ω)ω` (`p + m ≥ 2`) and
`ωP_p(ω)ω` (`p ≥ 1`). -/
theorem section_4_cancellation {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    (1 ≤ p → ∑ k, (∫ u, P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) •
        euclideanCliffordGenerator k = 0) ∧
      (1 < p + m → ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (euclideanCliffordGenerator i * euclideanCliffordGenerator k) = 0) ∧
      (1 < p + m → ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (euclideanCliffordGenerator k * euclideanCliffordGenerator i) = 0) ∧
      (1 ≤ p → ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u) *
        (euclideanSpaceEquiv m u) j ∂sphereMeasure m) •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k *
            euclideanCliffordGenerator j) = 0) :=
  sum_integral_sphere_sphericalMonogenicKernels hP

/-- **[BDeS04c, §4], pp. 488–489**, and **[BDeS04cb, Theorem 5.1 (i)], p. 2180**:
`U_{−m−p,p} + V_{−m−p,p} = Pv ωP_p(ω)/r^m + Pv P_p(ω)ω/r^m = −2(p + 1) Pv S_{p+1}(ω)/r^m`, the
building blocks of Horváth's scalar kernels. -/
theorem section_4_decomposition {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalMonogenicU m p P (-(m : ℝ) - p) φ + sphericalMonogenicV m p P (-(m : ℝ) - p) φ =
        (-2 * ((p : ℝ) + 1) * c) • (1 : EuclideanCliffordAlgebra m) :=
  hP.exists_tendsto_scalar_principalValue_U_add_V hm hpm hS hSs hSh hφ hcs

/-- **[BDeS04c, §4], p. 489**, and **[BDeS04cb, Theorem 5.1 (ii)], p. 2181** (for `p + 1`):
`Pv ωS_p(ω)/r^m = −(1/2p)(W_{−m−p+1,p−1} − T_{−m−p+1,p−1})`, `p ≥ 2`, coordinatewise. -/
theorem section_4_vector_decomposition {m p : ℕ} (hm : 0 < m) (hp : 2 ≤ p)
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

/-- **[BDeS04c, §4], p. 489**, and **[BDeS04cb, §1], p. 2174**: the convolution operators of the four
kernels, `K ∗ φ(y) = lim_{ε→0⁺} ∫_{|y−x|>ε} K(y − x)φ(x) dV(x)`, read through every functional `ℓ`. -/
theorem section_4_convolution {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanPoint m) :
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • euclideanCliffordGenerator k) *
            φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m)
              ((euclideanNorm (y - x))⁻¹ • (y - x)) *
            ∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • euclideanCliffordGenerator k) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m)
              ((euclideanNorm (y - x))⁻¹ • (y - x))) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m)
              ((euclideanNorm (y - x))⁻¹ • (y - x)) *
            (∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m)
              ((euclideanNorm (y - x))⁻¹ • (y - x))) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - p) fun z => φ (y - z)))) :=
  tendsto_convolution_sphericalMonogenic hp hm hP hφ hcs ℓ y

/-! ### [BDeS04cb, §4], pp. 2177–2180 -/

/-- **[BDeS04cb, Lemma 4.1 (i)], p. 2178**, coordinatewise for a solid harmonic `Q` of degree `p`:
`Q(x)∂^{2l}δ` is `0` for `l < p` and `2ᵖ l!/(l − p)! Q(∂)∂^{2l−2p}δ` for `l ≥ p`. -/
theorem lemma_4_1_i_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) (l : ℕ) :
    solidMul V Q (negLapPowDelta V l) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        polyDerivOp V Q p (negLapPowDelta V (l - p)) else 0 :=
  hQ.solidMul_negLapPowDelta_ite l

/-- **[BDeS04cb, Lemma 4.1 (ii)–(iii)], p. 2178**: `P_p(x)∂^{2l+1}δ` and `∂^{2l+1}δP_p(x)` are `0` for
`l < p` and `2ᵖ l!/(l − p)! P_p(∂)∂^{2l−2p+1}δ`, `2ᵖ l!/(l − p)! ∂^{2l−2p+1}δP_p(∂)` for `l ≥ p`, read
through every functional `ℓ`. -/
theorem lemma_4_1_ii_iii_b {m : ℕ} (hm : 0 < m) {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (l : ℕ) :
    (∑ k, ∑ i, (ℓ (euclideanCliffordGenerator k * euclideanCliffordGenerator i) : ℂ) •
        solidMul (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m)
        (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) l)) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        ∑ k, ∑ i, (ℓ (euclideanCliffordGenerator k * euclideanCliffordGenerator i) : ℂ) •
          polyDerivOp (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m) p
          (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) (l - p)))
      else 0) ∧
    (∑ k, ∑ i, (ℓ (euclideanCliffordGenerator i * euclideanCliffordGenerator k) : ℂ) •
        solidMul (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m)
        (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) l)) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        ∑ k, ∑ i, (ℓ (euclideanCliffordGenerator i * euclideanCliffordGenerator k) : ℂ) •
          polyDerivOp (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m) p
          (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) (l - p)))
      else 0) :=
  hP.dual_sum_solidMul_lineDerivOp_negLapPowDelta hm ℓ l

/-- **[BDeS04cb, Lemma 4.2 (i)], p. 2178**: for a solid harmonic `S` of degree `p + 1`,
`S(x)∂^{2l+2}δ` is `0` for `l < p` and `2^{p+1}(l + 1)!/(l − p)! S(∂)∂^{2l−2p}δ` for `l ≥ p`. -/
theorem lemma_4_2_i_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {S : V → ℝ}
    (hS : IsSolidHarmonic (p + 1) S) (l : ℕ) :
    solidMul V S (negLapPowDelta V (l + 1)) =
      if p + 1 ≤ l + 1 then ((2 : ℂ) ^ (p + 1) * ((l + 1).factorial / (l + 1 - (p + 1)).factorial : ℂ)) •
        polyDerivOp V S (p + 1) (negLapPowDelta V (l + 1 - (p + 1))) else 0 :=
  hS.solidMul_negLapPowDelta_ite (l + 1)

/-- **[BDeS04cb, Lemma 4.2 (ii)], p. 2178**, corrected, in a direction `v`, `P_p = ∂S_{p+1}` with
`v`-coordinate `∂_vS`: `S(x)∂^{2l+1}δ` is `0` for `l < p`, `−2ᵖp! P_p(∂)δ` for `l = p`, and
`2^{p+1} l!/(l − 1 − p)! [S(∂) − P_p(∂)∂/(2(l − p))]∂^{2l−2p−1}δ` for `l > p`; printed with
`∂^{2l−2p}δ` (`lemma_4_2_ii_b_printed`). -/
theorem lemma_4_2_ii_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {S : V → ℝ}
    (hS : IsSolidHarmonic (p + 1) S) (v : V) :
    (∀ l, l < p → solidMul V S (∂_{v} (negLapPowDelta V l)) = 0) ∧
    solidMul V S (∂_{v} (negLapPowDelta V p)) =
      -(((2 : ℂ) ^ p * p.factorial) • polyDerivOp V (dirDeriv v S) p (negLapPowDelta V 0)) ∧
    ∀ l, p < l → solidMul V S (∂_{v} (negLapPowDelta V l)) =
      ((2 : ℂ) ^ (p + 1) * (l.factorial / (l - 1 - p).factorial : ℂ)) •
        (polyDerivOp V S (p + 1) (∂_{v} (negLapPowDelta V (l - p - 1))) -
          (1 / (2 * ((l : ℂ) - p))) • polyDerivOp V (dirDeriv v S) p (negLapPowDelta V (l - p))) :=
  hS.solidMul_lineDerivOp_negLapPowDelta v

/-- **[BDeS04cb, Proposition 4.3], p. 2179**, times `a_m`. -/
theorem proposition_4_3_b {m : ℕ} (hm : 0 < m) {k : ℕ} {S φ : EuclideanPoint m → ℝ}
    (hS : ContDiff ℝ ∞ S) (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k + 1) * S x)
    (hΔ : hessianTrace S = 0) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    (∀ r, sphereIntegralRadialWeight m S φ (-r) = -sphereIntegralRadialWeight m S φ r) ∧
    (∀ n, Even n → iteratedDeriv n (sphereIntegralRadialWeight m S φ) 0 = 0) ∧
    (∀ l, l < k → iteratedDeriv (2 * l + 1) (sphereIntegralRadialWeight m S φ) 0 = 0) ∧
    ∀ l, iteratedDeriv (2 * l + 1) (sphereIntegralRadialWeight m S φ) 0 =
      (-1) ^ (k + l + 1) * (2 * l + 1).factorial /
        ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
        ((sphereMeasure m).real univ *
          ((-1) ^ (k + l + 1) * (hessianTrace^[k + l + 1] (fun x => S x * φ x)) 0)) :=
  harmonicMean_odd_taylor hm hS hh hΔ hφ hcs

/-- **[BDeS04cb, Proposition 4.4], p. 2179**, times `a_m`, `k ≥ 1`. -/
theorem proposition_4_4_b {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) {S φ : EuclideanPoint m → ℝ}
    (hS : ContDiff ℝ ∞ S) (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k) * S x)
    (hΔ : hessianTrace S = 0) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    (∀ r, (-r) * sphereIntegralRadialWeight m S φ (-r) = -(r * sphereIntegralRadialWeight m S φ r)) ∧
    (∀ n, Even n → iteratedDeriv n (fun r => r * sphereIntegralRadialWeight m S φ r) 0 = 0) ∧
    (∀ l, l < k →
      iteratedDeriv (2 * l + 1) (fun r => r * sphereIntegralRadialWeight m S φ r) 0 = 0) ∧
    ∀ l, iteratedDeriv (2 * l + 1) (fun r => r * sphereIntegralRadialWeight m S φ r) 0 =
      (-1) ^ (k + l) * (2 * l + 1).factorial /
        ((2 * (k + l)).factorial * sphericalMeanCoeff m (k + l)) *
        ((sphereMeasure m).real univ *
          ((-1) ^ (k + l) * (hessianTrace^[k + l] (fun x => S x * φ x)) 0)) :=
  harmonicMean_even_taylor hm hk hS hh hΔ hφ hcs

/-- **[BDeS04cb, Proposition 4.5], p. 2179**, times `a_m`, coordinate `j`. -/
theorem proposition_4_5_b {m : ℕ} (hm : 0 < m) {k : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    {S φ : EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous (2 * k) P)
    (hS : ∀ i, P i = coordDeriv i S) (hSs : ContDiff ℝ ∞ S)
    (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k + 1) * S x) (hΔ : hessianTrace S = 0)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    (∀ r, sphereIntegralRadialWeight m (fun x => x j * S x) φ (-r) =
      sphereIntegralRadialWeight m (fun x => x j * S x) φ r) ∧
    (∀ n, Odd n → iteratedDeriv n (sphereIntegralRadialWeight m (fun x => x j * S x) φ) 0 = 0) ∧
    (∀ l, l < k →
      iteratedDeriv (2 * l) (sphereIntegralRadialWeight m (fun x => x j * S x) φ) 0 = 0) ∧
    ∀ l, iteratedDeriv (2 * l) (sphereIntegralRadialWeight m (fun x => x j * S x) φ) 0 =
      (-1) ^ (k + l + 1) * (2 * l).factorial /
        (2 ^ (2 * k + 2 * l + 1) * (k + l).factorial) *
          (Real.Gamma ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + k + l + 1)) *
        ((sphereMeasure m).real univ *
          (-(-1) ^ (k + l) * coordDeriv j (hessianTrace^[k + l] (fun x => S x * φ x)) 0)) :=
  harmonicVectorMean_odd_taylor hm hP hS hSs hh hΔ hφ hcs j

/-- **[BDeS04cb, Proposition 4.6], p. 2179**, times `a_m`, coordinate `j`, `k ≥ 1`. -/
theorem proposition_4_6_b {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k)
    {P : Fin m → EuclideanPoint m → ℝ} {S φ : EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous (2 * k - 1) P) (hS : ∀ i, P i = coordDeriv i S)
    (hSs : ContDiff ℝ ∞ S) (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k) * S x)
    (hΔ : hessianTrace S = 0) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    (∀ r, (-r) * sphereIntegralRadialWeight m (fun x => x j * S x) φ (-r) =
      r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) ∧
    (∀ n, Odd n →
      iteratedDeriv n (fun r => r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) 0 = 0) ∧
    (∀ l, l < k → iteratedDeriv (2 * l)
      (fun r => r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) 0 = 0) ∧
    ∀ l, iteratedDeriv (2 * l)
        (fun r => r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) 0 =
      (-1) ^ (k + l) * (2 * l).factorial /
        (2 ^ (2 * k + 2 * l - 1) * (k + l - 1).factorial) *
          (Real.Gamma ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + k + l)) *
        ((sphereMeasure m).real univ *
          (-(-1) ^ (k + l - 1) * coordDeriv j (hessianTrace^[k + l - 1] (fun x => S x * φ x)) 0)) :=
  harmonicVectorMean_even_taylor hm hk hP hS hSs hh hΔ hφ hcs j

/-- **[BDeS04cb, Theorem 4.7], p. 2180**: `Y_{λ,p+1} = −(1/(2(p + 1)))(U_{λ+1,p} + V_{λ+1,p})`,
`⟨Y_{λ,p+1}, φ⟩ = a_m⟨Fp r₊^{λ+m+p_e}, Ξ⁰_{p+1}[φ]⟩`, real `λ`. -/
theorem theorem_4_7_Y_b {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    weightedFinitePart m (p % 2) (s + m + ((2 * (p / 2) : ℕ) : ℝ)) S φ •
        (1 : EuclideanCliffordAlgebra m) =
      (-(1 / (2 * ((p : ℝ) + 1)))) •
        (sphericalMonogenicU m p P (s + 1) φ + sphericalMonogenicV m p P (s + 1) φ) :=
  hP.harmonicY_eq hS hSs hSh hφ hcs s

/-- **[BDeS04cb, Theorem 4.7], p. 2180**: `Z_{λ,p+1} = −(1/(2(p + 1)))(W_{λ+1,p} − T_{λ+1,p})`,
`⟨Z_{λ,p+1}, φ⟩ = a_m⟨Fp r₊^{λ+m+p_e}, Ξ¹_{p+1}[φ]⟩`, in the coordinates `eⱼ`, real `λ`. -/
theorem theorem_4_7_Z_b {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    ∑ j, weightedFinitePart m (p % 2) (s + m + ((2 * (p / 2) : ℕ) : ℝ)) (fun x => x j * S x) φ •
        euclideanCliffordGenerator j =
      (-(1 / (2 * ((p : ℝ) + 1)))) •
        (sphericalMonogenicW m p P (s + 1) φ - sphericalMonogenicT m p P (s + 1) φ) :=
  hP.harmonicZ_eq hS hSs hSh hφ hcs s

/-! ### [BDeS04cb, §5], pp. 2180–2182 -/

/-- **[BDeS04cb, §5], p. 2180**: the cancellation of `Pv ωS_{p+1}(ω)/r^m`,
`∫_{S^{m−1}} ωⱼS_{p+1}(ω) dσ = 0` for `p ≥ 1`, here for `S_p` of degree `p ≥ 2`. -/
theorem section_5_cancellation_b {m p : ℕ} (hp : 2 ≤ p) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous (p - 1) P) {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x) (j : Fin m) :
    ∫ u, (euclideanSpaceEquiv m u) j * S (euclideanSpaceEquiv m u) ∂sphereMeasure m = 0 :=
  integral_sphere_coord_mul_scalar_eq_zero hp hP hS hSs hSh j

/-- **[BDeS04cb, §5], p. 2180**: in `Y_{−m−p−1,p+1} = Fp(1/r^m)S_{p+1}(ω)` one recognizes Horváth's
kernel: `Pv S_{p+1}(ω)/r^m` is `⟨Fp r₊^{λ+m+p_e}, Ξ⁰_{p+1}[φ]⟩` at `λ = −m − p − 1`. -/
theorem section_5_horvath_b {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y))
      (𝓝[>] 0) (𝓝 (weightedFinitePart m (p % 2)
        (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) S φ)) :=
  hP.tendsto_scalar_principalValue hm hpm hS hSs hSh hφ hcs

/-- **[BDeS04cb, §5], p. 2181**: `F[T_{−m−p,p}] = F[Pv P_p(ω)/r^m] =
i^{−p}π^{m/2}Γ(p/2)/Γ((m + p)/2) P_p(ω)`, `p ≥ 1`, read through every `ℓ`. -/
theorem section_5_fourier_T_b {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (∑ k, P k x • euclideanCliffordGenerator k)) fun x =>
      (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) * ℓ (∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_T hm hp ℓ

/-- **[BDeS04cb, §5], p. 2181**: `F[U_{−m−p,p}] = F[Pv ωP_p(ω)/r^m] =
i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) ωP_p(ω)`, read through every `ℓ`. -/
theorem section_5_fourier_U_b {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        ∑ k, P k x • euclideanCliffordGenerator k)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_U hm ℓ

/-- **[BDeS04cb, §5], p. 2181**: `F[V_{−m−p,p}] = F[Pv P_p(ω)ω/r^m] =
i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) P_p(ω)ω`, read through every `ℓ`. -/
theorem section_5_fourier_V_b {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ ((∑ k, P k x • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
        ℓ ((∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  hP.hasPrincipalValueFourier_V hm ℓ

/-- **[BDeS04cb, §5], p. 2181**: `F[W_{−m−p,p}] = F[Pv ωP_p(ω)ω/r^m] =
i^{−p}π^{m/2}Γ(p/2)/((m + p)Γ((m + p)/2)) (−pωP_p(ω)ω + (m − 2)P_p(ω))`, `p ≥ 1`, read through every
`ℓ`. -/
theorem section_5_fourier_W_b {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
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

/-- **[BDeS04cb, §5], p. 2181**: `F[Y_{−m−p−1,p+1}] = F[Pv S_{p+1}(ω)/r^m] =
i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) S_{p+1}(ω)` (Horváth's formula at `k = p + 1`). -/
theorem section_5_fourier_Y_b {m p : ℕ} (hm : 0 < m) {S : EuclideanPoint m → ℝ}
    (hS : ContDiff ℝ ∞ S) (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    (hΔ : hessianTrace S = 0) :
    HasPrincipalValueFourier m S fun x => (-Complex.I) ^ (p + 1) *
      ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p + 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((m : ℝ) + (p + 1 : ℕ)) / 2) : ℝ) : ℂ) * S x :=
  hasPrincipalValueFourier_harmonic hm (Nat.le_add_left 1 p) hS hh hΔ

/-- **[BDeS04cb, Proposition 5.2], p. 2181**: `F[Z_{−m−p−1,p+1}] = F[Pv ωS_{p+1}(ω)/r^m] =
i^{−p}π^{m/2}Γ(p/2)/((m + p)Γ((m + p)/2)) (−pωS_{p+1}(ω) + P_p(ω))`, `p ≥ 1`, read through every `ℓ`. -/
theorem proposition_5_2_b {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) (hSΔ : hessianTrace S = 0)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (∑ j, (x j * S x) • euclideanCliffordGenerator j))
      fun x => (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (∑ j, (x j * S x) • euclideanCliffordGenerator j) +
          ∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_Z hm hp hS hSs hSh hSΔ ℓ

/-! ### Errata: the printed forms that fail -/

/-- **[BDeS04c, §1], p. 486**, as printed: `H[f] = Pv(1/x) ∗ f` with `F[H[f]] = −i sgn y F[f]`; on a
one-dimensional `V` it fails, `Pv(1/x) ∗ f` having the symbol `−iπ sgn y` (`section_1_hilbert`). -/
theorem section_1_hilbert_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (hV : finrank ℝ V = 1) {v : V} (hv : ‖v‖ = 1) :
    ¬ ∀ (f : 𝓢(V, ℂ)) (y : V), temperedConvolve (uStar V v (-1)) f y =
      𝓕⁻ (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  not_forall_temperedConvolve_hilbert_line_printed hV hv

/-- **[BDeS04c, §3], p. 488**, as printed: `𝓗∂^{2k} = −2(2π)ᵏ/a_{m+1} (m + 1)⋯(m + 2k − 1)
U*_{−m−2k−1}` fails (at `k = 0`); the index is `−m − 2k` (`section_3_hilbert_dirac_even`). -/
theorem section_3_hilbert_dirac_even_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ (φ : EuclideanPoint m → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ (j : Fin m) (k : ℕ),
      (-1) ^ k * (2 / (sphereMeasure (m + 1)).real univ *
          -normalizedRadialUCoord m j (-(m : ℝ)) (hessianTrace^[k] φ)) =
        -(2 * (2 * π) ^ k / (sphereMeasure (m + 1)).real univ *
          (∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
            normalizedRadialUCoord m j (-(m : ℝ) - 2 * k - 1) φ) :=
  not_forall_hilbertDirac_even_printed hm

/-- **[BDeS04c, §3], p. 488**, as printed: the symbol `2π^{2k+1}T_{2k+1}` of `𝓗∂^{2k+1}` fails (at
`k = 1`); it is `(2πρ)^{2k+1}` (`section_3_symbol_odd`). -/
theorem section_3_symbol_odd_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    ¬ ∀ (k : ℕ) (f : 𝓢(V, ℂ)) (y : V),
      temperedConvolve ((((2 * π * Real.Gamma ((finrank ℝ V + 1) / 2) /
        π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 1))
          ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
        𝓕⁻ (fun ξ => ((2 * π ^ (2 * k + 1) * ‖ξ‖ ^ (2 * k + 1) : ℝ) : ℂ) * 𝓕 f ξ) y :=
  not_forall_hilbertDirac_odd_symbol_printed

/-- **[BDeS04c, §3], p. 488**, as printed: the symbol `i2π^{2k}U_{2k}` of `𝓗∂^{2k}` fails (at
`k = 0`); it is `iω(2πρ)^{2k}` (`section_3_symbol_even`), in a unit direction `v`. -/
theorem section_3_symbol_even_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {v : V}
    (hv : ‖v‖ = 1) :
    ¬ ∀ (k : ℕ) (f : 𝓢(V, ℂ)) (y : V),
      temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
        π ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ)))
          ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
        𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π ^ (2 * k) * ‖ξ‖ ^ (2 * k)) : ℝ) : ℂ) *
          𝓕 f ξ) y :=
  not_forall_hilbertKernel_even_symbol_printed hv

/-- **[BDeS04c, §3], p. 488**, as printed: `|∂^s_yα(y)| ≤ A_s(1 + |y|)ᵖ` for every `s` fails for the
multiplier `α(y) = 2π|y|` of `𝓗∂` (`p = 1`) and `s = 2`: the second derivative in a unit direction `v`
at `y = tu`, `u ⊥ v`, is `2π/t`. -/
theorem section_3_estimate_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ¬ ∃ A : ℝ, ∀ y : V,
      |deriv (fun s : ℝ => deriv (fun s' : ℝ => 2 * π * ‖y + s' • v‖) s) 0| ≤
        A * (1 + ‖y‖) ^ 1 :=
  not_exists_hilbertDirac_symbol_deriv_bound_printed hu hv huv

/-- **[BDeS04cb, §3], p. 2177**, as printed: `∂[f] = −2Γ(m/2 + 1)/π^{m/2−1} U*_{−m−1} ∗ f` fails; the
constant is `−2Γ(m/2 + 1)/π^{m/2}` (`section_3_dirac_b`). -/
theorem section_3_dirac_b_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    ¬ ∀ (v : V) (f : 𝓢(V, ℂ)) (y : V),
      temperedConvolve (((-(2 * Real.Gamma (finrank ℝ V / 2 + 1) /
        π ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ) - 1)) f y =
        ∂_{v} f y :=
  not_forall_temperedConvolve_dirac_printed

/-- **[BDeS04cb, Lemma 4.2 (ii)], p. 2178**, as printed: for `l > p`, `S_{p+1}(x)∂^{2l+1}δ =
2^{p+1} l!/(l − 1 − p)! [S_{p+1}(∂) − P_p(∂)∂/(2(l − p))]∂^{2l−2p}δ`, read through every `ℓ`, fails
(`m = 1`, `p = 0`, `S₁ = x₁`, `l = 1`, the scalar part); the exponent is `2l − 2p − 1`
(`lemma_4_2_ii_b`). -/
theorem lemma_4_2_ii_b_printed :
    ¬ ∀ (m p : ℕ) (S : EuclideanSpace ℝ (Fin m) → ℝ), IsSolidHarmonic (p + 1) S →
      ∀ l, p < l → ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
        ∑ i, (ℓ (euclideanCliffordGenerator i) : ℂ) • solidMul (EuclideanSpace ℝ (Fin m)) S
            (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) l)) =
          ((2 : ℂ) ^ (p + 1) * (l.factorial / (l - 1 - p).factorial : ℂ)) •
            ((ℓ 1 : ℂ) • polyDerivOp (EuclideanSpace ℝ (Fin m)) S (p + 1)
                (negLapPowDelta (EuclideanSpace ℝ (Fin m)) (l - p)) -
              (1 / (2 * ((l : ℂ) - p))) • ∑ k, ∑ i,
                (ℓ (euclideanCliffordGenerator k * euclideanCliffordGenerator i) : ℂ) •
                  polyDerivOp (EuclideanSpace ℝ (Fin m))
                    (dirDeriv (EuclideanSpace.single k (1 : ℝ)) S) p
                    (∂_{EuclideanSpace.single i (1 : ℝ)}
                      (negLapPowDelta (EuclideanSpace ℝ (Fin m)) (l - p)))) :=
  not_forall_solidMul_lineDerivOp_negLapPowDelta_printed

end CliffordAnalysis.BDeS04c
