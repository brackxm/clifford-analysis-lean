/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.DiracDeltaPowerMul
public import ClassicalAnalysis.NormalizedRadial.FinitePart

/-!
# [BDeS04b]: On the Fourier transform of distributions and differential operators

F. Brackx and H. De Schepper, "On the Fourier transform of distributions and differential operators
in Clifford analysis," *Complex Variables, Theory and Application* 49(15), 2004, 1079–1091,
doi:10.1080/02781070412331320457 (Zbl 1067.30088; the data from Crossref and zbMATH).  Read in the
authors' preprint (11 pp.), whose pages are cited, "p. N", the published pagination having no fixed
offset from them.  §1, p. 1: introduction.  §2, pp. 2–3: Clifford analysis.  §3, pp. 3–6: the
spherical means, Lemma 3.1, Remark 3.2, the distributions `T_λ`, `U_λ` (3.1)–(3.2), their
normalizations `T*_λ`, `U*_λ`, Lemmas 3.3–3.5.  §4, pp. 6–7: Proposition 4.1 and Example 1.  §5,
pp. 7–9: the Fourier symbols of `∂`, `H`, `Δ`, `H∂` as convolutions, Propositions 5.1–5.2.  §6,
pp. 9–10: Riesz's and Horváth's kernels.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝ^m` with the Clifford algebra `R_{0,m}`, `x = rω`,
`∂ = ∑ eⱼ∂ⱼ`, `∂² = −Δ`, `E = r∂_r`, `Γ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)`, the Fourier transform
`F[f](y) = ∫ f(x) e^{−2πi⟨x, y⟩} dx`, which is mathlib's `𝓕`.  The library's: `ℝ^m` is a
finite-dimensional real inner product space `V`, `m = d = dim V ≥ 1`, test functions are complex
Schwartz functions, distributions mathlib's `𝓢'(V, ℂ)` (`⟨F[T], φ⟩ = ⟨T, Fφ⟩`,
`⟨∂_vT, φ⟩ = −⟨T, ∂_vφ⟩`, `⟨⟨x, u⟩T, φ⟩ = ⟨T, ⟨x, u⟩φ⟩`); `T*_λ` is `tStar V λ`, the coordinate of
the vector-valued `U*_λ` in a direction `v` is `uStar V v λ`, multiplication by `⟨x, u⟩` is
`innerCoordMul V u`, `(T ∗ f)(y) = ⟨T, f(y − ·)⟩` is `temperedConvolve`.  For the statements on the
finite parts of [BDS04] the setting is that of `Literature/BrackxEtAl2004SphericalMeans.lean`: real
`φ` on `EuclideanPoint m`, smooth with compact support, `Δ = hessianTrace`, `∂ⱼ = coordDeriv j`,
`T_λ = radialFinitePart m λ`, the coordinates of `U_λ` `radialFinitePartCoord m j λ`, their
continuations in the complex `λ` `finitePartCont` of the radial means; `φ` as a Schwartz function on
`EuclideanSpace ℝ (Fin m)` is `testSchwartz`.

Where the formal statement departs from the paper:

* Clifford-valued identities are stated through their components: the scalar and bivector parts of
  `xU*`, `∂U*`, `x∂^{2l+1}δ`, the vector and trivector parts of `Γ[U*]`, the components `⟨ω, u⟩L_{vw}`
  of `∂_ω = ωΓ`; with an orthonormal basis `b`, `xU = ∑ eᵢeⱼxᵢUⱼ` has scalar part `−∑ xᵢUᵢ`, so the
  printed `xU* = −T*` reads `∑ᵢ ⟨x, bᵢ⟩⟨U*⟩_{bᵢ} = T*`, and `∂U* = −2πT*` reads
  `∑ᵢ ∂_{bᵢ}⟨U*⟩_{bᵢ} = 2πT*`;
* Lemma 3.1 and Remark 3.2 are stated as the identities of test functions at the origin behind them:
  with `⟨∂^{2l}δ, φ⟩ = ((−Δ)ˡφ)(0)`, `⟨∂^{2l+1}δ, φ⟩ⱼ = −∂ⱼ(−Δ)ˡφ(0)`, `x^{2k} = (−1)ᵏ|x|^{2k}`, the
  signs on both sides agree and drop out; the products `(2l)(2l − 2)⋯` are `evenDescProd`,
  `c(c − 2)⋯` `shiftDescProd`; (ii) is indexed by `k + 1`;
* `T*_λ`, `U*_λ` for `Re λ ≤ −m` are defined through Proposition 4.1 itself (the library's
  `tStar`, `uStar`); that they are the paper's normalizations is proved: off the poles `λ = −m − k`
  in the complex `λ` (`section_3_normalization_T`, `_U`), and for every real `λ` but the exceptional
  `−m − 2l` (resp. `−m − 2l − 1`) with the finite parts of [BDS04], which at the removable points
  `−m − 2l − 1` (resp. `−m − 2l`) are the monomial pseudofunctions — the limits by which the paper
  defines `T*` and `U*` there; their values `(−Δ)ˡδ`, `∂^{2l+1}δ` at the exceptional points are
  proved, not definitions; the normalizations are stated on real test functions with compact
  support, where [BDS04]'s `T_λ` lives;
* Lemma 3.5 is stated with `E = ∑ᵢ ⟨x, bᵢ⟩∂_{bᵢ}` and `L_{uv} = ⟨x, u⟩∂_v − ⟨x, v⟩∂_u` on `𝓢'`;
* §4's classical `F[T_λ]` is stated on the strip `−m < λ < 0` ([Bra24b]'s
  `fourierDual_normPowFunctional`), the paper citing it for all `λ`; past the strip it is
  Proposition 4.1;
* §5: the four "exact meanings" are stated as the identities `∂f = c U*_{−m−1} ∗ f`,
  `−Δf = c T*_{−m−2} ∗ f` and, for `H` and `H∂`, as `c U*_{−m} ∗ f = 𝓕⁻[iξ F[f]]`,
  `c T*_{−m−1} ∗ f = 𝓕⁻[2πρ F[f]]` (the symbol as an inverse Fourier transform; `H f` need not be
  integrable); `F[∂f] = 2πiy F[f]` is mathlib's `SchwartzMap.fourier_lineDerivOp_eq`;
* Proposition 5.1: its first two lines are `F[Ef] = −(m + E)F[f]` and `F[L_{uv}f] = L_{uv}F[f]`; the
  scalar parts of the next four lines (`x∂` has scalar part `−E` and `e_ue_v`-part `L_{uv}`, `∂x`
  has `−(m + E)` and `−L_{uv}`) are stated where they are new: `F[(m + E)f] = −E F[f]`,
  `F[−(m + 2E)f] = (m + 2E)F[f]`, and the anti-invariance of `E + m/2`; their bivector parts are the
  second line;
* Proposition 5.2: `(−Δ)^{−1/2}` is the paper's `½ Γ((m−1)/2)/π^{(m+1)/2} T*_{1−m} ∗`, `m ≥ 2`, and
  `∂_r f = ∂f[x/|x|]`; `F{∂_ω} = iH[Γ]` is stated in components, for `⟨ω, u⟩L_{vw}f`, with the general
  `F[⟨ω, u⟩h] = i⟨H F[h]⟩_u` it rests on;
* §6: `R_α` is `rieszStar α = Γ((m−α)/2)/(2^α π^{(α+m)/2}) T*_{α−m}`; in the historical comment of
  §6 the printed `F[R_α] = (2π)^{−m}ρ^{−α}` is read with Riesz's transform
  `F′[f](ξ) = (2π)^{−m} ∫ f(x) e^{−i⟨x, ξ⟩} dx` (`rieszFourierSchwartz`), for which it holds for `α < m`
  (`R_0 = δ ↦ (2π)^{−m}`); with this paper's `F` the transform is `(2πρ)^{−α}`, also stated; Horváth's `N_α = −∇R_{α+1}` for `α ≠ m − 1` (where `R_{α+1}` is the logarithmic kernel).

Not stated: §§1–2 (introduction, and the background of Clifford analysis the paper cites from
[2], [7]: `∂ = ω∂_r + ∂_ω/r`, `∆*`, the commutation relations); the derivatives of `Σ⁰`, `Σ¹` at
`r = 0` (p. 3) and the fundamental solutions and Hilbert kernel among `T_λ`, `U_λ` (pp. 4–5),
restated from [3] = [BDS04] (`Literature/BrackxEtAl2004SphericalMeans.lean`); the symbols
`F{∂} = 2πiy`, `F{H} = iξ`, `F{−Δ} = 4π²ρ²`, `F{H∂} = 2πρ` as cited from [5], beyond their
"exact meanings"; the "completely formal" calculations of p. 8 (the paper's own word) with
`(−Δ)^{−1/2}(−Δ)^{1/2} = I` and `(−Δ)^{−1/2}[f] = H[E_m ∗ f]` cited from [9]; Riesz's logarithmic
`R_{m+2l}` (a definition cited from [11]); the comments of §6 on poles and on "no Riesz kernels
anymore" (commentary; `F` permuting `{T*_λ}` is Proposition 4.1).

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDeS04b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace CliffordAnalysis.BDeS04b

open ClassicalAnalysis

/-! ### §3: Lemma 3.1 and Remark 3.2 -/

/-- **[BDeS04b, Lemma 3.1 (i)], p. 4**: `x^{2k}∂^{2l}δ = (2l)(2l − 2)⋯(2l − 2k + 2)
(m + 2l − 2)(m + 2l − 4)⋯(m + 2l − 2k) ∂^{2l−2k}δ`, applied to `φ`:
`Δˡ(|y|^{2k}φ)(0) = ⋯ Δ^{l−k}φ(0)`. -/
theorem lemma_3_1_i {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (k l : ℕ)
    (hkl : k ≤ l) :
    hessianTrace^[l] (fun y => normSqPow m k y * φ y) 0 =
      evenDescProd l k * shiftDescProd (m + 2 * l - 2) k * hessianTrace^[l - k] φ 0 :=
  iterate_hessianTrace_normSqPow_mul_zero hφ k l hkl

/-- **[BDeS04b, Lemma 3.1 (ii)], p. 4**: `x^{2k−1}∂^{2l}δ = (2l)⋯(2l − 2k + 2)(m + 2l − 2)⋯
(m + 2l − 2k + 2) ∂^{2l−2k+1}δ`, applied to `φ` in coordinates, with `k + 1` for `k`:
`Δˡ(|y|^{2k}yⱼφ)(0) = ⋯ ∂ⱼΔ^{l−k−1}φ(0)`. -/
theorem lemma_3_1_ii {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    (k l : ℕ) (hkl : k + 1 ≤ l) :
    hessianTrace^[l] (fun y => normSqPow m k y * (y j * φ y)) 0 =
      evenDescProd l (k + 1) * shiftDescProd (m + 2 * l - 2) k *
        coordDeriv j (hessianTrace^[l - (k + 1)] φ) 0 :=
  iterate_hessianTrace_normSqPow_mul_coord_mul_zero hφ j k l hkl

/-- **[BDeS04b, Lemma 3.1 (iii)], p. 4**: `x^{2k}∂^{2l+1}δ = ∂^{2l+1}δ x^{2k} = (2l)⋯(2l − 2k + 2)
(m + 2l)(m + 2l − 2)⋯(m + 2l − 2k + 2) ∂^{2l−2k+1}δ`, applied to `φ` in coordinates. -/
theorem lemma_3_1_iii {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    (k l : ℕ) (hkl : k ≤ l) :
    coordDeriv j (hessianTrace^[l] (fun y => normSqPow m k y * φ y)) 0 =
      evenDescProd l k * shiftDescProd (m + 2 * l) k * coordDeriv j (hessianTrace^[l - k] φ) 0 :=
  coordDeriv_iterate_hessianTrace_normSqPow_mul_zero hφ j k l hkl

/-- **[BDeS04b, Lemma 3.1 (iv)], p. 4**: `x^{2k+1}∂^{2l+1}δ = (2l)⋯(2l − 2k + 2)(m + 2l)⋯(m + 2l − 2k)
∂^{2l−2k}δ`, its scalar part applied to `φ`. -/
theorem lemma_3_1_iv {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (k l : ℕ)
    (hkl : k ≤ l) :
    ∑ a, coordDeriv a (hessianTrace^[l] (fun y => normSqPow m k y * (y a * φ y))) 0 =
      evenDescProd l k * shiftDescProd (m + 2 * l) (k + 1) * hessianTrace^[l - k] φ 0 :=
  sum_coordDeriv_iterate_hessianTrace_normSqPow_mul_coord_mul_zero hφ k l hkl

/-- **[BDeS04b, Lemma 3.1 (iv)], p. 4**: `x^{2k+1}∂^{2l+1}δ = ∂^{2l+1}δ x^{2k+1}`, their bivector parts
agreeing: `∂ₐΔˡ(|y|^{2k}y_bφ)(0) = ∂_bΔˡ(|y|^{2k}yₐφ)(0)`. -/
theorem lemma_3_1_iv_comm {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (k l : ℕ)
    (a b : Fin m) :
    coordDeriv a (hessianTrace^[l] (fun y => normSqPow m k y * (y b * φ y))) 0 =
      coordDeriv b (hessianTrace^[l] (fun y => normSqPow m k y * (y a * φ y))) 0 :=
  ClassicalAnalysis.coordDeriv_iterate_hessianTrace_normSqPow_mul_coord_mul_zero_comm hφ k l a b

/-- **[BDeS04b, Remark 3.2], p. 4**: `x^{2l}∂^{2l}δ = 2^{2l} l! Γ(m/2 + l)/Γ(m/2) δ`. -/
theorem remark_3_2_even {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (l : ℕ) :
    hessianTrace^[l] (fun y => normSqPow m l y * φ y) 0 =
      2 ^ (2 * l) * l.factorial * (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2)) * φ 0 :=
  ClassicalAnalysis.iterate_hessianTrace_normSqPow_self_mul_zero hm hφ l

/-- **[BDeS04b, Remark 3.2], p. 4**: `x^{2l+1}∂^{2l+1}δ = 2^{2l+1} l! Γ(m/2 + l + 1)/Γ(m/2) δ`. -/
theorem remark_3_2_odd {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (l : ℕ) :
    ∑ a, coordDeriv a (hessianTrace^[l] (fun y => normSqPow m l y * (y a * φ y))) 0 =
      2 ^ (2 * l + 1) * l.factorial * (Real.Gamma (m / 2 + l + 1) / Real.Gamma (m / 2)) * φ 0 :=
  ClassicalAnalysis.sum_coordDeriv_iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero hm hφ l

/-- **[BDeS04b, Remark 3.2], p. 4**: `x^{p+1}∂^pδ = 0`, for `p = 2l` in coordinates and for
`p = 2l + 1` in coordinates. -/
theorem remark_3_2_vanish {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    (l : ℕ) :
    hessianTrace^[l] (fun y => normSqPow m l y * (y j * φ y)) 0 = 0 ∧
      coordDeriv j (hessianTrace^[l] (fun y => normSqPow m (l + 1) y * φ y)) 0 = 0 :=
  ⟨iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero hφ j l,
      coordDeriv_iterate_hessianTrace_normSqPow_succ_self_mul_zero hφ j l⟩

/-! ### §3: the normalized distributions -/

/-- **[BDeS04b, §3], p. 5**: `T*_λ = π^{(λ+m)/2} T_λ/Γ((λ+m)/2)`, `T_λ = a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`
(3.1), off the poles `λ = −m − k` of `T_λ`, for complex `λ`. -/
theorem section_3_normalization_T {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(m : ℂ) - k) :
    tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) s *
        finitePartCont (fun r => (sphereIntegralRadial m φ r : ℂ)) (s + m - 1) :=
  tStar_testSchwartz_eq_finitePartCont hm hφ hcs hs

/-- **[BDeS04b, §3], p. 5**: `U*_λ = π^{(λ+m+1)/2} U_λ/Γ((λ+m+1)/2)`,
`U_λ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩` (3.2), off the poles, in each coordinate. -/
theorem section_3_normalization_U {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) {s : ℂ}
    (hs : ∀ k : ℕ, s ≠ -(m : ℂ) - k) :
    uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 1) *
        finitePartCont (fun r => (sphereIntegralRadialCoord m j φ r : ℂ)) (s + m - 1) :=
  uStar_testSchwartz_eq_finitePartCont hm hφ hcs j hs

/-- **[BDeS04b, §3], p. 5**: `T*_λ = π^{(λ+m)/2} T_λ/Γ((λ+m)/2)` for real `λ ≠ −m − 2l`, with the
finite part of [BDS04]; at `λ = −m − 2l − 1` the defining limit is the monomial pseudofunction. -/
theorem section_3_normalization_T_real {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) :
    tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) s * (radialFinitePart m s φ : ℂ) :=
  tStar_testSchwartz_eq_radialFinitePart hm hφ hcs hs

/-- **[BDeS04b, §3], p. 5**: `U*_λ = π^{(λ+m+1)/2} U_λ/Γ((λ+m+1)/2)` for real `λ ≠ −m − 2l − 1`, in
each coordinate; at `λ = −m − 2l` the defining limit is the monomial pseudofunction. -/
theorem section_3_normalization_U_real {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l - 1) :
    uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 1) * (radialFinitePartCoord m j s φ : ℂ) :=
  uStar_testSchwartz_eq_radialFinitePartCoord hm hφ hcs j hs

/-- **[BDeS04b, §3], p. 5**: `T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡδ`. -/
theorem section_3_exceptional_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (l : ℕ)
    (φ : 𝓢(V, ℂ)) :
    tStar V (-(finrank ℝ V : ℂ) - 2 * l) φ =
      ((Real.pi ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) :=
  tStar_neg_finrank_sub_two_mul l φ

/-- **[BDeS04b, §3], p. 5**: `U*_{−m−2l−1} = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂^{2l+1}δ`, in the
direction `v`, `⟨∂^{2l+1}δ, φ⟩_v = −((−Δ)ˡ∂_vφ)(0)`. -/
theorem section_3_exceptional_U {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (l : ℕ) (v : V)
    (φ : 𝓢(V, ℂ)) :
    uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1) φ =
      ((Real.pi ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} φ)) 0) :=
  uStar_neg_finrank_sub_two_mul_sub_one l v φ

/-- **[BDeS04b, §3], p. 5**: `λ ↦ T*_λ` and `λ ↦ U*_λ` are entire mappings from `ℂ` to `S'(ℝ^m)`. -/
theorem section_3_entire {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun s => tStar V s φ) ∧ Differentiable ℂ (fun s => uStar V v s φ) :=
  ⟨differentiable_tStar φ, differentiable_uStar v φ⟩

/-- **[BDeS04b, Lemma 3.3 (i)], p. 5**: `x T*_λ = (λ + m)/(2π) U*_{λ+1}`, in each direction. -/
theorem lemma_3_3_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (s : ℂ) :
    innerCoordMul V v (tStar V s) = ((s + finrank ℝ V) / (2 * Real.pi)) • uStar V v (s + 1) :=
  innerCoordMul_tStar v s

/-- **[BDeS04b, Lemma 3.3 (ii)], p. 5**: `x U*_λ = U*_λ x = −T*_{λ+1}`: the scalar part
`∑ᵢ ⟨x, bᵢ⟩⟨U*_λ⟩_{bᵢ} = T*_{λ+1}` and the bivector part `⟨x, u⟩⟨U*_λ⟩_v = ⟨x, v⟩⟨U*_λ⟩_u`. -/
theorem lemma_3_3_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (u v : V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (uStar V (b i) s) = tStar V (s + 1) ∧
      innerCoordMul V u (uStar V v s) = innerCoordMul V v (uStar V u s) :=
  ⟨sum_innerCoordMul_uStar b s, innerCoordMul_uStar_comm u v s⟩

/-- **[BDeS04b, Lemma 3.4 (i)], p. 5**: `∂T*_λ = λ U*_{λ−1}`, in each direction. -/
theorem lemma_3_4_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (s : ℂ) :
    ∂_{v} (tStar V s) = s • uStar V v (s - 1) :=
  lineDerivOp_tStar v s

/-- **[BDeS04b, Lemma 3.4 (ii)], p. 5**: `∂U*_λ = U*_λ∂ = −2π T*_{λ−1}`: the scalar part
`∑ᵢ ∂_{bᵢ}⟨U*_λ⟩_{bᵢ} = 2π T*_{λ−1}` and the bivector part `∂_u⟨U*_λ⟩_v = ∂_v⟨U*_λ⟩_u`. -/
theorem lemma_3_4_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (u v : V) (s : ℂ) :
    ∑ i, ∂_{b i} (uStar V (b i) s) = (2 * Real.pi : ℂ) • tStar V (s - 1) ∧
      ∂_{u} (uStar V v s) = ∂_{v} (uStar V u s) :=
  ⟨sum_lineDerivOp_uStar b s, lineDerivOp_uStar_comm u v s⟩

/-- **[BDeS04b, Lemma 3.5 (i)], p. 5**: `E[T*_λ] = λT*_λ` and `E[U*_λ] = λU*_λ`,
`E = ∑ᵢ ⟨x, bᵢ⟩∂_{bᵢ}`. -/
theorem lemma_3_5_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (v : V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (∂_{b i} (tStar V s)) = s • tStar V s ∧
      ∑ i, innerCoordMul V (b i) (∂_{b i} (uStar V v s)) = s • uStar V v s :=
  ⟨sum_innerCoordMul_lineDerivOp_tStar b s, sum_innerCoordMul_lineDerivOp_uStar b v s⟩

/-- **[BDeS04b, Lemma 3.5 (ii)], p. 5**: `Γ[T*_λ] = 0` (every `L_{uv}T*_λ` vanishes) and
`Γ[U*_λ] = (m − 1)U*_λ`: its vector part `∑ⱼ L_{u bⱼ}⟨U*_λ⟩_{bⱼ} = (m − 1)⟨U*_λ⟩_u` and its
trivector part `L_{ab}U_c − L_{ac}U_b + L_{bc}U_a = 0`. -/
theorem lemma_3_5_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (bs : OrthonormalBasis ι ℝ V) (u v a b c : V) (s : ℂ) :
    innerCoordMul V u (∂_{v} (tStar V s)) - innerCoordMul V v (∂_{u} (tStar V s)) = 0 ∧
      ∑ i, (innerCoordMul V u (∂_{bs i} (uStar V (bs i) s)) -
          innerCoordMul V (bs i) (∂_{u} (uStar V (bs i) s))) =
        ((finrank ℝ V : ℂ) - 1) • uStar V u s ∧
      (innerCoordMul V a (∂_{b} (uStar V c s)) - innerCoordMul V b (∂_{a} (uStar V c s))) -
          (innerCoordMul V a (∂_{c} (uStar V b s)) - innerCoordMul V c (∂_{a} (uStar V b s))) +
          (innerCoordMul V b (∂_{c} (uStar V a s)) - innerCoordMul V c (∂_{b} (uStar V a s))) =
        0 :=
  ⟨angularMomentum_tStar u v s, sum_angularMomentum_uStar bs u s,
    angularMomentum_uStar_trivector a b c s⟩

/-- **[BDeS04b, Lemma 3.5 (iii)], p. 5**: `(E + Γ)[U*_λ] = (λ + m − 1)U*_λ`, its vector part (for
`T*` (iii) is (i) and (ii)). -/
theorem lemma_3_5_iii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (u : V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (∂_{b i} (uStar V u s)) +
        ∑ i, (innerCoordMul V u (∂_{b i} (uStar V (b i) s)) -
          innerCoordMul V (b i) (∂_{u} (uStar V (b i) s))) =
      (s + finrank ℝ V - 1) • uStar V u s :=
  euler_add_angularMomentum_uStar b u s

/-! ### §4: the Fourier spectra -/

/-- **[BDeS04b, Proposition 4.1 (i)], p. 6**: `F[T*_λ] = T*_{−λ−m}` for every `λ ∈ ℂ`. -/
theorem proposition_4_1_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (s : ℂ) :
    𝓕 (tStar V s) = tStar V (-s - finrank ℝ V) :=
  fourier_tStar s

/-- **[BDeS04b, Proposition 4.1 (ii)], p. 6**: `F[U*_λ] = −i U*_{−λ−m}` for every `λ ∈ ℂ`. -/
theorem proposition_4_1_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V) (s : ℂ) :
    𝓕 (uStar V v s) = (-Complex.I) • uStar V v (-s - finrank ℝ V) :=
  fourier_uStar v s

/-- **[BDeS04b, §4], p. 6**, the classical `F[T_λ] = π^{−λ−m/2} Γ((λ+m)/2)/Γ(−λ/2) T_{−λ−m}`, on the
strip `−m < λ < 0` (`F[T] = T ∘ F⁻¹` there). -/
theorem section_4_fourier_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {l : ℝ} (hl : l < 0)
    (hld : -(finrank ℝ V : ℝ) < l) :
    fourierDual (normPowFunctional (V := V) hl.le hld) =
      ((Real.pi ^ (-l - finrank ℝ V / 2) * Real.Gamma ((l + finrank ℝ V) / 2) /
        Real.Gamma (-l / 2) : ℝ) : ℂ) •
        normPowFunctional (V := V) (neg_sub_finrank_nonpos hld)
          (neg_finrank_lt_neg_sub_finrank hl) :=
  fourierDual_normPowFunctional hl hld

/-- **[BDeS04b, §4], p. 6**: `F[T_{2l}] = (−Δ/4π²)ˡδ`: `∫ |x|^{2l} Fφ = (4π²)^{−l} ((−Δ)ˡφ)(0)`. -/
theorem section_4_fourier_T_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (l : ℕ) (φ : 𝓢(V, ℂ)) :
    ∫ ξ, (‖ξ‖ : ℂ) ^ (2 * l) * 𝓕 φ ξ =
      ((4 * Real.pi ^ 2 : ℂ) ^ l)⁻¹ * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) :=
  integral_norm_pow_mul_fourier_eq l φ

/-- **[BDeS04b, §4], p. 6**: `F[∂δ] = 2πi y`, in the direction `v`. -/
theorem section_4_fourier_dirac_delta {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (v : V) (φ : 𝓢(V, ℂ)) :
    -(∂_{v} (𝓕 φ)) 0 = ∫ y, (2 * Real.pi * Complex.I * ⟪y, v⟫_ℝ) * φ y :=
  neg_lineDerivOp_fourier_apply_zero v φ

/-- **[BDeS04b, §4], p. 6**: `F[∂^{2l}δ] = (2πi)^{2l}y^{2l} = (2π)^{2l}|y|^{2l}` (the printed
`(2π)ˡ` is an erratum, `section_4_fourier_dirac_power_printed`). -/
theorem section_4_fourier_dirac_power {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (l : ℕ) (φ : 𝓢(V, ℂ)) :
    (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (𝓕 φ)) 0 =
      ∫ y, ((2 * Real.pi) ^ (2 * l) * ‖y‖ ^ (2 * l) : ℂ) * φ y :=
  neg_one_pow_mul_iterate_laplacian_fourier_apply_zero l φ

/-- **[BDeS04b, Example 1], p. 7**: `F[ω] = −i Γ((m+1)/2)/π^{(m+1)/2} U*_{−m}`, in the direction
`v`. -/
theorem example_1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (φ : 𝓢(V, ℂ)) :
    ∫ x, ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * 𝓕 φ x =
      -Complex.I * ((Real.Gamma ((finrank ℝ V + 1) / 2) /
        Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) * uStar V v (-(finrank ℝ V : ℂ)) φ :=
  integral_inner_div_norm_mul_fourier v φ

/-- **[BDeS04b, Example 1], p. 7**: `F[ω] = −(2i/a_{m+1}) Fp ω/r^m = (2i/a_{m+1}) Pv ω̄/r^m`, on a
real test function in coordinates: `U*_{−m} = U_{−m}`, the principal value of `ω/r^m`. -/
theorem example_1_principal_value {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    ∫ x, ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖x‖ : ℝ) : ℂ) * 𝓕 (testSchwartz hφ hcs) x =
      -Complex.I * ((Real.Gamma ((m + 1) / 2) / Real.pi ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
        (radialFinitePartCoord m j (-(m : ℝ)) φ : ℂ) ∧
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) :=
  integral_coord_div_norm_mul_fourier_testSchwartz hm hφ hcs j

/-! ### §5: Fourier symbols -/

/-- **[BDeS04b, §5], p. 7**: `∂[f] = −2π Γ(m/2 + 1)/π^{m/2+1} U*_{−m−1} ∗ f`, in the direction `v`
(whose Fourier transform is `2πiy F[f]`). -/
theorem section_5_dirac {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (((-(2 * Real.pi * Real.Gamma (finrank ℝ V / 2 + 1) /
      Real.pi ^ ((finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ) - 1)) f y =
      ∂_{v} f y :=
  temperedConvolve_uStar_neg_finrank_sub_one v f y

/-- **[BDeS04b, §5], p. 7**: `H[f] = −Γ((m+1)/2)/π^{(m+1)/2} U*_{−m} ∗ f` has the symbol `iξ`:
`⟨H[f]⟩_v = F⁻¹[i⟨ξ, v⟩/|ξ| F[f]]`. -/
theorem section_5_hilbert {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
      Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y =
      𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_uStar_neg_finrank v f y

/-- **[BDeS04b, §5], p. 8**: `−Δ[f] = 4 Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2} ∗ f`. -/
theorem section_5_laplace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (f : 𝓢(V, ℂ))
    (y : V) :
    temperedConvolve ((((4 * Real.Gamma (finrank ℝ V / 2 + 1) /
      Real.pi ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 2)) f y =
      -(Δ f) y :=
  temperedConvolve_tStar_neg_finrank_sub_two f y

/-- **[BDeS04b, §5], pp. 7–8**: `F[−Δ[f]] = 4π²ρ² F[f]` (the printed `4πρ²` on p. 8 is an erratum,
`section_5_laplace_printed`). -/
theorem section_5_laplace_symbol {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 (-(Δ f)) y = ((4 * Real.pi ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ) * 𝓕 f y :=
  fourier_neg_laplacian f y

/-- **[BDeS04b, §5], p. 8**: `H∂[f] = 2π Γ((m+1)/2)/π^{(m+1)/2} T*_{−m−1} ∗ f` has the symbol `2πρ`:
`H∂[f] = F⁻¹[2π|ξ| F[f]]`. -/
theorem section_5_hilbert_dirac {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (f : 𝓢(V, ℂ))
    (y : V) :
    temperedConvolve ((((2 * Real.pi * Real.Gamma ((finrank ℝ V + 1) / 2) /
      Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 1)) f y =
      𝓕⁻ (fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_tStar_neg_finrank_sub_one f y

/-- **[BDeS04b, §5], p. 8**, "quite basically": `F[xⱼ∂_{x_k}f] = −(δⱼₖ F[f] + y_k∂_{y_j}F[f])`, for
directions `u`, `v`. -/
theorem section_5_basic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) (u v y : V) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : V => inner ℝ x u) (∂_{v} f)) y =
      -((inner ℝ u v : ℂ) * 𝓕 f y + (inner ℝ y v : ℂ) * ∂_{u} (𝓕 f) y) :=
  fourier_smulLeftCLM_inner_lineDerivOp_apply f u v y

/-- **[BDeS04b, Proposition 5.1], p. 8**: `F{E} = −(m + E)`. -/
theorem proposition_5_1_E {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) :
    𝓕 (eulerSchwartz V f) = -((finrank ℝ V : ℂ) • 𝓕 f + eulerSchwartz V (𝓕 f)) :=
  fourier_eulerSchwartz f

/-- **[BDeS04b, Proposition 5.1], p. 8**: `F{Γ} = Γ`, componentwise `F[L_{uv}f] = L_{uv}F[f]`. -/
theorem proposition_5_1_Gamma {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (u v : V) (f : 𝓢(V, ℂ)) :
    𝓕 (angularSchwartz V u v f) = angularSchwartz V u v (𝓕 f) :=
  fourier_angularSchwartz u v f

/-- **[BDeS04b, Proposition 5.1], p. 8**: `F{−∂x} = F{m + E − Γ} = −(E + Γ) = x∂`, scalar part:
`F[(m + E)f] = −E F[f]`. -/
theorem proposition_5_1_neg_dirac_x {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) :
    𝓕 ((finrank ℝ V : ℂ) • f + eulerSchwartz V f) = -eulerSchwartz V (𝓕 f) :=
  fourier_finrank_smul_add_eulerSchwartz f

/-- **[BDeS04b, Proposition 5.1], p. 8**: `F{x∂ + ∂x} = F{−(m + 2E)} = m + 2E`, scalar part. -/
theorem proposition_5_1_anticommutator {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) :
    𝓕 (-((finrank ℝ V : ℂ) • f + (2 : ℂ) • eulerSchwartz V f)) =
      (finrank ℝ V : ℂ) • 𝓕 f + (2 : ℂ) • eulerSchwartz V (𝓕 f) :=
  fourier_neg_finrank_smul_add_two_smul_eulerSchwartz f

/-- **[BDeS04b, §5], p. 8**: the anti-invariance of `E + m/2` under the Fourier transform. -/
theorem section_5_anti_invariance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) :
    𝓕 (eulerSchwartz V f + ((finrank ℝ V : ℂ) / 2) • f) =
      -(eulerSchwartz V (𝓕 f) + ((finrank ℝ V : ℂ) / 2) • 𝓕 f) :=
  fourier_eulerSchwartz_add_half_finrank f

/-- **[BDeS04b, Proposition 5.2], p. 9**: `F{∂_r} = −2π(−Δ)^{−1/2}[m + E]`, `m ≥ 2`,
`(−Δ)^{−1/2}[g] = ½ Γ((m−1)/2)/π^{(m+1)/2} T*_{1−m} ∗ g`. -/
theorem proposition_5_2_radial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (hd : 2 ≤ finrank ℝ V) (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 (radialDerivFun f) y =
      -2 * Real.pi * ((Real.Gamma (((finrank ℝ V : ℝ) - 1) / 2) /
        (2 * Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        temperedConvolve (tStar V (1 - finrank ℝ V))
          ((finrank ℝ V : ℂ) • 𝓕 f + eulerSchwartz V (𝓕 f)) y :=
  fourier_radialDerivFun hd f y

/-- **[BDeS04b, Proposition 5.2], p. 9**: `F{∂_ω} = iH[Γ]`, componentwise:
`F[⟨ω, u⟩L_{vw}f] = i⟨H[L_{vw}F[f]]⟩_u`. -/
theorem proposition_5_2_angular {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (u v w : V)
    (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 (fun x => ((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) * angularSchwartz V v w f x) y =
      Complex.I * temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
        Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V u (-(finrank ℝ V : ℂ)))
        (angularSchwartz V v w (𝓕 f)) y :=
  fourier_inner_div_norm_mul_angularSchwartz u v w f y

/-! ### §6: Riesz's and Horváth's kernels -/

/-- **[BDeS04b, §6], p. 9**: `R_α = Γ((m−α)/2)/(2^α π^{m/2} Γ(α/2)) Fp r^{α−m}
= Γ((m−α)/2)/(2^α π^{(α+m)/2}) T*_{α−m}`, `α ≠ −2l`. -/
theorem section_6_riesz {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {α : ℝ} (hα : ∀ l : ℕ, α ≠ -(2 * l : ℝ)) :
    rieszStar (V := EuclideanSpace ℝ (Fin m)) α (testSchwartz hφ hcs) =
      ((Real.Gamma ((m - α) / 2) / (2 ^ α * Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (α / 2)) : ℝ) :
        ℂ) * (radialFinitePart m (α - m) φ : ℂ) :=
  rieszStar_testSchwartz hm hφ hcs hα

/-- **[BDeS04b, §6], p. 9**: `R_{−2l} = (−Δ)ˡδ = 2^{2l}Γ(m/2 + l)/π^{m/2−l} T*_{−m−2l}`. -/
theorem section_6_riesz_neg_two_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (l : ℕ)
    (φ : 𝓢(V, ℂ)) :
    rieszStar (V := V) (-(2 * l : ℝ)) φ = (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0 :=
  rieszStar_neg_two_mul l φ

/-- **[BDeS04b, §6], p. 9**, with this paper's `F`: `F[R_α] = (2πρ)^{−α}` for `α < m` (compare
`section_6_riesz_fourier_riesz`). -/
theorem section_6_riesz_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {α : ℝ}
    (hα : α < finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    𝓕 (rieszStar (V := V) α) φ = ∫ ξ, (((2 * Real.pi * ‖ξ‖) ^ (-α) : ℝ) : ℂ) * φ ξ :=
  fourier_rieszStar hα φ

/-- **[BDeS04b, §6], p. 9**: `F[R_α] = (2π)^{−m} ρ^{−α}` for `α < m`, `F` read as Riesz's transform
`F′[f](ξ) = (2π)^{−m} ∫ f(x) e^{−i⟨x, ξ⟩} dx` (`rieszFourierSchwartz`):
`⟨R_α, F′φ⟩ = (2π)^{−m} ∫ |ξ|^{−α} φ(ξ) dξ`. -/
theorem section_6_riesz_fourier_riesz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {α : ℝ}
    (hα : α < finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    rieszStar (V := V) α (rieszFourierSchwartz V φ) =
      (((2 * Real.pi) ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) * ∫ ξ, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * φ ξ :=
  rieszStar_rieszFourierSchwartz hα φ

/-- **[BDeS04b, §6], p. 10**: Horváth's `N_α = −∇R_{α+1} ≈ Γ((m−α+1)/2)/(2^α π^{(α+m+1)/2}) U*_{α−m}`,
in each direction, `α ≠ m − 1`. -/
theorem section_6_horvath {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {α : ℝ}
    (hα : α ≠ finrank ℝ V - 1) (v : V) :
    -∂_{v} (rieszStar (V := V) (α + 1)) =
      ((Real.Gamma ((finrank ℝ V - α + 1) / 2) /
        (2 ^ α * Real.pi ^ ((α + finrank ℝ V + 1) / 2)) : ℝ) : ℂ) • uStar V v ((α : ℂ) - finrank ℝ V) :=
  neg_lineDerivOp_rieszStar hα v

/-- **[BDeS04b, §6], p. 10**: `N₁ ≈ (1/a_m) ω/r^{m−1} = Γ(m/2)/(2π^{m/2+1}) U*_{1−m}`, in the
direction `v`. -/
theorem section_6_newton {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (φ : 𝓢(V, ℂ)) :
    ((Real.Gamma (finrank ℝ V / 2) / (2 * Real.pi ^ ((finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) *
      uStar V v (1 - finrank ℝ V) φ =
      ∫ x, ((Real.Gamma (finrank ℝ V / 2) / (2 * Real.pi ^ ((finrank ℝ V : ℝ) / 2)) *
        (⟪x, v⟫_ℝ / ‖x‖ ^ finrank ℝ V) : ℝ) : ℂ) * φ x :=
  uStar_one_sub_finrank_apply v φ

/-- **[BDeS04b, §6], p. 10**: `∂(−Γ(m/2)/(2π^{m/2+1}) U*_{1−m}) = δ`, the scalar part (the bivector
part vanishes by Lemma 3.4 (ii)). -/
theorem section_6_fundamental_solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ((Real.Gamma (finrank ℝ V / 2) / (2 * Real.pi ^ ((finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) •
      ∑ i, ∂_{b i} (uStar V (b i) (1 - finrank ℝ V)) = TemperedDistribution.delta (0 : V) :=
  sum_lineDerivOp_uStar_one_sub_finrank b

/-! ### Errata: the printed forms that fail -/

/-- **[BDeS04b, §4], p. 6**, as printed: `F[∂^{2l}δ] = (2πi)^{2l}y^{2l} = (2π)ˡ|y|^{2l}`; it fails at
`l = 1` (the factor is `(2π)^{2l}`). -/
theorem section_4_fourier_dirac_power_printed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] :
    ¬ ∀ (l : ℕ) (φ : 𝓢(V, ℂ)), (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (𝓕 φ)) 0 =
      ∫ y, ((2 * Real.pi) ^ l * ‖y‖ ^ (2 * l) : ℂ) * φ y :=
  not_forall_iterate_laplacian_fourier_printed

/-- **[BDeS04b, §5], p. 8**, as printed: `F[−Δ[f]] = 4Γ(m/2 + 1)/π^{m/2−1} T*_2 F[f] = 4πρ² F[f]`;
it fails (the factor is `4π²`). -/
theorem section_5_laplace_printed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    ¬ ∀ (f : 𝓢(V, ℂ)) (y : V), 𝓕 (-(Δ f)) y = ((4 * Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ) * 𝓕 f y :=
  not_forall_fourier_neg_laplacian_printed

end CliffordAnalysis.BDeS04b
