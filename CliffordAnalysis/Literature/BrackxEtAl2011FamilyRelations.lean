/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicStarRelations

/-!
# [BDKDE11]: Properties from and relationships between the families `T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}`, `W*_{λ,p}`

F. Brackx, B. De Knock, H. De Schepper and D. Eelbode, "Properties from and relationships between
the families of distributions `T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}` and `W*_{λ,p}`," technical report
(8 pp., numbered 1–8, running head "Summary"), unpublished.  The document prints no author, date or
affiliation: the authors are those its file name in the author's collection gives (`fb_bdk_hds_de`),
the year that of its PDF (created 23 April 2011); the key keeps that year.  Read in the PDF and its
LaTeX source, whose page numbers are the ones cited here.  It summarizes, for the normalized
families of [BDKD06] and [BDKD06b], their definitions and exceptional values, the families
`T*_λ`, `U*_λ`, `V*_λ`, `W*_λ` of `p = 0`, the relations to them, the action of `∂` and the
multiplication by `x` from both sides, and the Fourier spectra.  §1, pp. 1–2: `T*_{λ,p}`.  §2,
pp. 3–4: `U*_{λ,p}`, with `U_{−m−2p+1,p}∂` at the hiatus of [BDKD06b, Lemma 4.1].  §3, pp. 5–6:
`V*_{λ,p}`, with `∂V_{−m−2p+1,p}`.  §4, pp. 7–8: `W*_{λ,p}`.

The report's results the library proves, each stated as the report states it and proved by one
declaration of the library.  The setting is that of `Literature/BrackxEtAl2006FourierSpectra.lean`
([BDKD06]) and `Literature/BrackxEtAl2006SpecificFamily.lean` ([BDKD06b]): `P_p = ∑ₖ Pₖbₖ` a
homogeneous monogenic of degree `p` (`IsCliffordMonogenicHomogeneous p P b`, the `bₖ` linearly
independent), vector-valued (`IsVectorMonogenicHomogeneous p P`, `bₖ = eₖ`) wherever `W` enters;
real test functions `φ` on `EuclideanPoint m`, smooth with compact support, `p_e = 2⌊p/2⌋`,
`e = p % 2`; [BDS03]'s `T_{λ,p}`, `W_{λ,p}` (`sphericalMonogenicT`, `sphericalMonogenicW`, real `λ`,
the monomial pseudofunctions at the negative integers), and for complex `λ` their continuations
`weightedFinitePartCont m e (weightT P 𝐠 ℓ) φ (λ + m − 1 + p_e)`, `… (weightW P ℓ) …` read by a
linear functional `ℓ`.  The normalized families: `T*_{λ,p}` in the coordinate `bₖ`
(`sphericalTStarCoord`) or read by `ℓ` (`sphericalTStarDual`), `ℓ(U*_{λ,p})`, `ℓ(V*_{λ,p})`,
`ℓ(W*_{λ,p})` (`sphericalUStarCoord`, `sphericalVStarCoord`, `sphericalWStarCoord`), for every
complex `λ`; [BDeS04b]'s `T*_λ = tStar` and the components `uStar V v λ` of `U*_λ = ∑ⱼ eⱼU*_{λ,j}`.
A Clifford-valued tempered distribution `A` is the family `ℓ ↦ ℓ(A)`; `xA`, `Ax`, `∂A`, `A∂` are
`cliffordMulLeftX`, `cliffordMulRightX`, `cliffordDiracLeft`, `cliffordDiracRight`; `𝓕` is
mathlib's Fourier transform.

Where the formal statement departs from the report:

* Clifford-valued distributions are stated through every linear functional `ℓ` (`T*_{λ,p}` and its
  normalization through the coordinates `bₖ`); `P_p` is Clifford-valued where the library allows it
  (the definitions, the Fourier spectra, `∂T*`, `T*∂`, `xT*`, `T*x`, `∂U*`, `xU*`, `V*∂`, `V*x`)
  and vector-valued, as in [BDKD06b], where `W` enters;
* the report's `p ∈ ℕ` for `U*_{λ,p}∂`, `∂V*_{λ,p}` and `p ≠ 0` for `∂W*_{λ,p}`, `W*_{λ,p}∂` mark
  that its `p = 0` is the scalar `P_0 = 1`; a vector-valued `P_0` is a constant vector, for which the
  formulas hold as stated, and they are stated for every `p`.  The scalar case `p = 0` is stated
  through `T*_λ` and `U*_λ`: `U*_λ∂ = ∂U*_λ = −2πT*_{λ−1}` through its scalar part
  `−∑ⱼ ∂ⱼU*_{λ,j} = −2πT*_{λ−1}` and its bivector part `∂ᵢU*_{λ,j} = ∂ⱼU*_{λ,i}`;
* the quotients `Γ(z)/Γ(z + p)` of the relations to `p = 0` are read as `1/(z)_p`, which they are
  under the report's conditions; `T*_λP_p` is `⟨T*_λ, Pₖφ⟩` in the coordinate `bₖ`, `U*_λP_p` is
  `∑ᵢₖ ℓ(eᵢbₖ)⟨U*_λ, Pₖφ⟩_{eᵢ}`, and `xP_px W*_{λ−2}` is `−⟨T*_{λ−2}, ℓ(xP_px)φ⟩` (the note
  `W*_λ = −T*_λ`); the relations are also stated in the form `(z)_p T*_{λ,p} = π^pT*_λP_p`, which
  holds for every `λ`;
* the normalizations `U*_{λ,p} = π^{(λ+m+1)/2+p}U_{λ,p}/Γ(…)`, `V*_{λ,p}` likewise, are stated off
  the integers of the finite part, as in [BDKD06b] (`T*`, `W*` off the poles); at the exceptional
  values `∂^{2K}δ` acts by `(−1)ᴷΔᴷ(·)(0)` and `(∂^{2K+1}δ)P_p` by
  `ℓ(∑ᵢₖ −(−1)ᴷ∂ᵢΔᴷ(Pₖφ)(0) eᵢbₖ)`; for `T*_λ`, `U*_λ` (p. 1, p. 3) through [BDeS04b]'s
  `(−Δ)ˡ` and the components of `∂^{2l+1}δ`; the definitions of `V*_λ` (p. 5) and `W*_λ` (p. 7) are
  those of `U*_λ` and of `−T*_λ` by the report's notes `V*_λ = U*_λ`, `W*_λ = −T*_λ`, which are
  stated (the latter as `W_λ = r^{λ−2}x² = −r^λ = −T_λ`);
* `xT*_{λ,p}` and `T*_{λ,p}x` carry `((λ + m)/2 + p)/π` for the printed `(λ + m + 2p)/(2π)`, and
  `𝓕` the factor `(−i)^k` for `i^{−k}`;
* the "Extra" limits are stated on test functions, for the continuations in `λ`, `xT_{λ,p}` acting
  by `∑ⱼ eⱼ⟨T_{λ,p}, xⱼφ⟩` (`T_{λ,p}x` by `∑ⱼ ⟨T_{λ,p}, xⱼφ⟩eⱼ`), with
  `U_{−m−2p+1,p} = U*_{−m−2p+1,p}/π`, `V_{−m−2p+1,p} = V*_{−m−2p+1,p}/π` (the normalizing factor
  is `π` there), as [BDKD06b, Proposition 3.6 (iii)] is stated;
* the computation of `U_{−m−2p+1,p}∂` (p. 4) and `∂V_{−m−2p+1,p}` (p. 6) is stated as limits in the
  complex `λ`: the limit of `(m − 2)T_{λ−1,p} + (λ − 1)W_{λ−1,p}` is
  `(m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p} + a_m/((2p + 2)! C(p + 1)) ⟨xP_pxΔ^{p+1}δ, φ⟩`, where
  `T_{−m−2p,p}`, `W_{−m−2p,p}` at their pole are [BDS03]'s distributions there, the monomial
  pseudofunctions, which the library proves to be the constant coefficients of the Laurent series
  (the reading the report's middle line needs), and `a_m/((2j)! C(j))` is `radialResidueCoeff m j`;
  the line `… + Res_{λ=−m−2p+1}W_{λ−1,p}` is the same limit with [BDKD06b, Proposition 3.5]'s
  residue, stated there; "So `U*_{−m−2p+1,p}∂ = …`" is stated on test functions.

Not stated: the report's title and running head; the definitions as such (each is stated as the
identity it gives for the library's entire families); the duplicate formulas of §3, where its
`∂V*_λ = V*_λ∂` (p = 0) is §2's statement for `V*_λ = U*_λ` and its middle lines for
`∂V_{−m−2p+1,p}` repeat §2's.

Errata: none.  Every printed formula was checked against the library's proofs (and against the
published forms of [BDKD06], [BDKD06b]): all hold as printed, under the readings above.

This file is [BDKDE11]'s reference key: `references.md` points here and records how the report was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

open ClassicalAnalysis

namespace CliffordAnalysis.BDKDE11

/-! ### §1: `T*_{λ,p}`, pp. 1–2 -/

/-- **[BDKDE11, §1], p. 1**: `T*_{λ,p} = π^{(λ+m)/2+p}T_{λ,p}/Γ((λ+m)/2+p)` for real
`λ ≠ −m − 2p − 2l`, coordinate `bₖ`. -/
theorem section_1_definition {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_of_ne hb hφ hcs hm k hs

/-- **[BDKDE11, §1], p. 1**: `T*_{−m−2p−2l,p} = (−1)ᵖ l! π^{m/2−l}/(2^{2p+2l}(p + l)!
Γ(m/2 + p + l)) P_p∂^{2p+2l}δ = (−1)ˡ ⋯ P_pΔ^{p+l}δ`, coordinate `bₖ`. -/
theorem section_1_definition_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_exceptional hb hφ hcs hm k l

/-- **[BDKDE11, §1], p. 1**: `T*_λ = π^{(λ+m)/2}T_λ/Γ((λ+m)/2)` for real `λ ≠ −m − 2l`. -/
theorem section_1_definition_zero {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) :
    tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) s * (radialFinitePart m s φ : ℂ) :=
  tStar_testSchwartz_eq_radialFinitePart hm hφ hcs hs

/-- **[BDKDE11, §1], p. 1**: `T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) ∂^{2l}δ`,
`⟨∂^{2l}δ, φ⟩ = ((−Δ)ˡφ)(0)`. -/
theorem section_1_definition_zero_exceptional {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (l : ℕ) (φ : 𝓢(V, ℂ)) :
    tStar V (-(finrank ℝ V : ℂ) - 2 * l) φ =
      ((Real.pi ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) :=
  tStar_neg_finrank_sub_two_mul l φ

/-- **[BDKDE11, §1], p. 1**: for `λ ≠ −m − 2l`, `l = 0, …, p − 1`,
`T*_{λ,p} = π^p Γ((λ + m)/2)/Γ((λ + m)/2 + p) T*_λP_p`, coordinate `bₖ`. -/
theorem section_1_relation {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (k : ι) {s : ℂ}
    (hs : ∀ l : ℕ, l < p → s ≠ -m - 2 * l) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    sphericalTStarCoord m p P k s φ = (Real.pi : ℂ) ^ p / pochC ((s + m) / 2) p *
      tStar (EuclideanSpace ℝ (Fin m)) s (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) :=
  hP.sphericalTStarCoord_eq_tStar hb hm k hs φ

/-- **[BDKDE11, §1], p. 1**, the relation for every `λ`:
`((λ + m)/2)_p T*_{λ,p} = π^p T*_λP_p`, coordinate `bₖ`. -/
theorem section_1_relation_entire {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (k : ι) (s : ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    pochC ((s + m) / 2) p * sphericalTStarCoord m p P k s φ =
      (Real.pi : ℂ) ^ p * tStar (EuclideanSpace ℝ (Fin m)) s
        (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) :=
  hP.pochC_mul_sphericalTStarCoord hb hm k s φ

/-- **[BDKDE11, §1], p. 1**: for `(λ, p) ∈ ℂ × ℕ₀`, `∂T*_{λ,p} = λU*_{λ−1,p}`. -/
theorem section_1_dirac_left {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordDiracLeft (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      s • sphericalUStarCoord m p P b ℓ (s - 1) :=
  hP.cliffordDiracLeft_sphericalTStar hb hm s

/-- **[BDKDE11, §1], p. 1**: for `(λ, p) ∈ ℂ × ℕ₀`, `T*_{λ,p}∂ = λV*_{λ−1,p}`. -/
theorem section_1_dirac_right {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordDiracRight (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      s • sphericalVStarCoord m p P b ℓ (s - 1) :=
  hP.cliffordDiracRight_sphericalTStar hb hm s

/-- **[BDKDE11, §1], p. 2**: for `(λ, p) ∈ ℂ × ℕ₀`, `xT*_{λ,p} = (λ + m + 2p)/(2π) U*_{λ+1,p}`. -/
theorem section_1_mul_left {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      (((s + m) / 2 + p) / Real.pi) • sphericalUStarCoord m p P b ℓ (s + 1) :=
  hP.cliffordMulLeftX_sphericalTStar hb hm s

/-- **[BDKDE11, §1], p. 2**: for `(λ, p) ∈ ℂ × ℕ₀`, `T*_{λ,p}x = (λ + m + 2p)/(2π) V*_{λ+1,p}`. -/
theorem section_1_mul_right {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      (((s + m) / 2 + p) / Real.pi) • sphericalVStarCoord m p P b ℓ (s + 1) :=
  hP.cliffordMulRightX_sphericalTStar hb hm s

/-- **[BDKDE11, §1], p. 2, Extra**: `lim_{λ→−m−2p} xT_{λ,p} = U_{−m−2p+1,p}` on test functions,
coordinate `ℓ`, `U_{−m−2p+1,p} = U*_{−m−2p+1,p}/π`. -/
theorem section_1_extra_left {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightT P euclideanCliffordGenerator (ℓ ∘ₗ LinearMap.mulLeft ℝ (euclideanCliffordGenerator j)))
          (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (-m - 2 * p + 1)
        (testSchwartz hφ hcs) / Real.pi)) :=
  hP.tendsto_cliffordMulLeftX_sphericalT hφ hcs hm ℓ

/-- **[BDKDE11, §1], p. 2, Extra**: `lim_{λ→−m−2p} T_{λ,p}x = V_{−m−2p+1,p}` on test functions,
coordinate `ℓ`, `V_{−m−2p+1,p} = V*_{−m−2p+1,p}/π`. -/
theorem section_1_extra_right {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightT P euclideanCliffordGenerator (ℓ ∘ₗ LinearMap.mulRight ℝ (euclideanCliffordGenerator j)))
          (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (-m - 2 * p + 1)
        (testSchwartz hφ hcs) / Real.pi)) :=
  hP.tendsto_cliffordMulRightX_sphericalT hφ hcs hm ℓ

/-- **[BDKDE11, §1], p. 2**: `F[T*_{λ,p}] = i^{−p}T*_{−λ−m−2p,p}` for every `(λ, p) ∈ ℂ × ℕ₀`,
coordinate `bₖ`. -/
theorem section_1_fourier {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (k : ι) (s : ℂ) :
    𝓕 (sphericalTStarCoord m p P k s) =
      ((-Complex.I) ^ p) • sphericalTStarCoord m p P k (-s - m - 2 * p) :=
  hP.fourier_sphericalTStarCoord hb hm k s

/-! ### §2: `U*_{λ,p}`, pp. 3–4 -/

/-- **[BDKDE11, §2], p. 3**: `U*_{λ,p} = π^{(λ+m+1)/2+p}U_{λ,p}/Γ((λ+m+1)/2+p)` for real `λ` off the
integers of the finite part, coordinate `ℓ`. -/
theorem section_2_definition {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalUStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalU m p P b s φ) : ℂ) :=
  hP.sphericalUStarCoord_testSchwartz_ofReal hφ hcs hb hm ℓ hs

/-- **[BDKDE11, §2], p. 3**: `U*_{−m−2p−2l−1,p} = (−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+1}(p + l)!
Γ(m/2 + p + l + 1)) (∂^{2p+2l+1}δ)P_p`, coordinate `ℓ`. -/
theorem section_2_definition_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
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

/-- **[BDKDE11, §2], p. 3**: `U*_λ = π^{(λ+m+1)/2}U_λ/Γ((λ+m+1)/2)` for real `λ ≠ −m − 2l − 1`, in
each component. -/
theorem section_2_definition_zero {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l - 1) :
    uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 1) * (radialFinitePartCoord m j s φ : ℂ) :=
  uStar_testSchwartz_eq_radialFinitePartCoord hm hφ hcs j hs

/-- **[BDKDE11, §2], p. 3**: `U*_{−m−2l−1} = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂^{2l+1}δ`, in the
direction `v`: `⟨∂^{2l+1}δ, φ⟩_v = −((−Δ)ˡ∂_vφ)(0)`. -/
theorem section_2_definition_zero_exceptional {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (l : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1) φ =
      ((Real.pi ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} φ)) 0) :=
  uStar_neg_finrank_sub_two_mul_sub_one l v φ

/-- **[BDKDE11, §2], p. 3**: for `λ ≠ −m − 2l − 1`, `l = 0, …, p − 1`,
`U*_{λ,p} = π^p Γ((λ + m + 1)/2)/Γ((λ + m + 1)/2 + p) U*_λP_p`, coordinate `ℓ`. -/
theorem section_2_relation {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ}
    (hs : ∀ l : ℕ, l < p → s ≠ -m - 2 * l - 1) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    sphericalUStarCoord m p P b ℓ s φ = (Real.pi : ℂ) ^ p / pochC ((s + m + 1) / 2) p *
      ∑ i, ∑ k, (ℓ (euclideanCliffordGenerator i * b k) : ℂ) *
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) s
          (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) :=
  hP.sphericalUStarCoord_eq_uStar hb hm ℓ hs φ

/-- **[BDKDE11, §2], p. 3**, the relation for every `λ`:
`((λ + m + 1)/2)_p U*_{λ,p} = π^p U*_λP_p`, coordinate `ℓ`. -/
theorem section_2_relation_entire {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    pochC ((s + m + 1) / 2) p * sphericalUStarCoord m p P b ℓ s φ =
      (Real.pi : ℂ) ^ p * ∑ i, ∑ k, (ℓ (euclideanCliffordGenerator i * b k) : ℂ) *
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) s
          (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) :=
  hP.pochC_mul_sphericalUStarCoord hb hm ℓ s φ

/-- **[BDKDE11, §2], p. 3**: for `(λ, p) ∈ ℂ × ℕ₀`, `∂U*_{λ,p} = −2πT*_{λ−1,p}`. -/
theorem section_2_dirac_left {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordDiracLeft (fun ℓ => sphericalUStarCoord m p P b ℓ s) = fun ℓ =>
      (-(2 * Real.pi : ℂ)) • sphericalTStarDual m p P b ℓ (s - 1) :=
  hP.cliffordDiracLeft_sphericalUStar hb hm s

/-- **[BDKDE11, §2], p. 3**: for `λ ≠ −m − 2p + 1`,
`U*_{λ,p}∂ = 2π/(λ + m + 2p − 1) ((m − 2)T*_{λ−1,p} + (λ − 1)W*_{λ−1,p})`. -/
theorem section_2_dirac_right {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {s : ℂ} (hs : s ≠ -m - 2 * p + 1) :
    cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ s) =
      fun ℓ => (2 * Real.pi / (s + m + 2 * p - 1) : ℂ) •
        (((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (s - 1) +
          (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) :=
  hP.cliffordDiracRight_sphericalUStar hm hs

/-- **[BDKDE11, §2], p. 3**, `p = 0`: `U*_λ∂ = ∂U*_λ = −2πT*_{λ−1}`, the scalar part
`∑ⱼ ∂ⱼU*_{λ,j} = 2πT*_{λ−1}`. -/
theorem section_2_dirac_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, ∂_{b i} (uStar V (b i) s) = (2 * Real.pi : ℂ) • tStar V (s - 1) :=
  sum_lineDerivOp_uStar b s

/-- **[BDKDE11, §2], p. 3**, `p = 0`: `U*_λ∂ = ∂U*_λ`, the bivector part `∂ᵤU*_{λ,v} = ∂ᵥU*_{λ,u}`. -/
theorem section_2_dirac_zero_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (s : ℂ) : ∂_{u} (uStar V v s) = ∂_{v} (uStar V u s) :=
  lineDerivOp_uStar_comm u v s

/-- **[BDKDE11, §2], p. 4**: `U_{−m−2p+1,p}∂ = lim_{λ→−m−2p+1} ((m − 2)T_{λ−1,p} +
(λ − 1)W_{λ−1,p})`, on test functions, coordinate `ℓ`, `U_{−m−2p+1,p}∂ = U*_{−m−2p+1,p}∂/π`. -/
theorem section_2_dirac_right_limit {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - 1) * weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) + ((m : ℂ) - 2) *
          weightedFinitePartCont m (p % 2) (weightT P euclideanCliffordGenerator ℓ) φ
            (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p + 1))
      (𝓝 (cliffordDiracRight
        (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (-m - 2 * p + 1)) ℓ
          (testSchwartz hφ hcs) / Real.pi)) :=
  hP.tendsto_sphericalW_add_sphericalT_cliffordDiracRight hφ hcs hm ℓ

/-- **[BDKDE11, §2], p. 4**: `lim_{λ→−m−2p+1} ((m − 2)T_{λ−1,p} + (λ − 1)W_{λ−1,p}) =
(m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p} + Res_{λ=−m−2p+1}W_{λ−1,p} = (m − 2)T_{−m−2p,p} −
(m + 2p)W_{−m−2p,p} + a_m/((2p + 2)! C(p + 1)) xP_pxΔ^{p+1}δ`, on test functions, coordinate `ℓ`
(and so for `∂V_{−m−2p+1,p}` on p. 6). -/
theorem section_2_dirac_right_limit_eq {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - 1) * weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) + ((m : ℂ) - 2) *
          weightedFinitePartCont m (p % 2) (weightT P euclideanCliffordGenerator ℓ) φ
            (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p + 1))
      (𝓝 (((m : ℂ) - 2) * (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - 2 * p) φ) : ℂ) -
        ((m : ℂ) + 2 * p) * (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - 2 * p) φ) : ℂ) +
        ((radialResidueCoeff m (p + 1) *
          hessianTrace^[p + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ))) :=
  hP.tendsto_sphericalW_add_sphericalT hφ hcs hm ℓ

/-- **[BDKDE11, §2], p. 4**: `U*_{−m−2p+1,p}∂ = π((m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p}) +
2πW*_{−m−2p,p}`, on test functions, coordinate `ℓ`. -/
theorem section_2_dirac_right_exceptional {m p : ℕ} (hm : 0 < m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ
        (-m - 2 * p + 1)) ℓ (testSchwartz hφ hcs) =
      Real.pi * (((m : ℂ) - 2) * (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - 2 * p) φ) : ℂ) -
        ((m : ℂ) + 2 * p) * (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - 2 * p) φ) : ℂ)) +
      2 * Real.pi * sphericalWStarCoord m p P ℓ (-m - 2 * p) (testSchwartz hφ hcs) :=
  hP.cliffordDiracRight_sphericalUStar_neg hφ hcs hm ℓ

/-- **[BDKDE11, §2, Remark], p. 4**: `(m − 2)T*_{−m−2p,p} − (m + 2p)W*_{−m−2p,p} = 0`. -/
theorem section_2_remark {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ((m : ℂ) + 2 * p) • sphericalWStarCoord m p P ℓ (-m - 2 * p) -
      ((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - 2 * p) = 0 :=
  hP.sphericalWStarCoord_neg hm ℓ

/-- **[BDKDE11, §2], p. 4**: for `(λ, p) ∈ ℂ × ℕ₀`, `xU*_{λ,p} = −T*_{λ+1,p}`. -/
theorem section_2_mul_left {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalUStarCoord m p P b ℓ s) = fun ℓ =>
      -sphericalTStarDual m p P b ℓ (s + 1) :=
  hP.cliffordMulLeftX_sphericalUStar hb hm s

/-- **[BDKDE11, §2], p. 4**: for `(λ, p) ∈ ℂ × ℕ₀`, `U*_{λ,p}x = W*_{λ+1,p}`. -/
theorem section_2_mul_right {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ s) =
      fun ℓ => sphericalWStarCoord m p P ℓ (s + 1) :=
  hP.cliffordMulRightX_sphericalUStar hm s

/-- **[BDKDE11, §2], p. 4**: `F[U*_{λ,p}] = i^{−p−1}U*_{−λ−m−2p,p}`. -/
theorem section_2_fourier {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) :
    𝓕 (sphericalUStarCoord m p P b ℓ s) =
      ((-Complex.I) ^ (p + 1)) • sphericalUStarCoord m p P b ℓ (-s - m - 2 * p) :=
  hP.fourier_sphericalUStarCoord hb hm ℓ s

/-! ### §3: `V*_{λ,p}`, pp. 5–6 -/

/-- **[BDKDE11, §3], p. 5**: `V*_{λ,p} = π^{(λ+m+1)/2+p}V_{λ,p}/Γ((λ+m+1)/2+p)` for real `λ` off the
integers of the finite part, coordinate `ℓ`. -/
theorem section_3_definition {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalVStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalV m p P b s φ) : ℂ) :=
  hP.sphericalVStarCoord_testSchwartz_ofReal hφ hcs hb hm ℓ hs

/-- **[BDKDE11, §3], p. 5**: `V*_{−m−2p−2l−1,p} = (−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+1}(p + l)!
Γ(m/2 + p + l + 1)) P_p(∂^{2p+2l+1}δ)`, coordinate `ℓ`. -/
theorem section_3_definition_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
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

/-- **[BDKDE11, §3, Note], p. 5**: `V*_λ = U*_λ`, for `P_0 = 1`. -/
theorem section_3_note {m : ℕ} (P : Unit → EuclideanPoint m → ℝ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) :
    sphericalVStarCoord m 0 P (fun _ => 1) ℓ s = sphericalUStarCoord m 0 P (fun _ => 1) ℓ s :=
  sphericalVStarCoord_one_eq_U P ℓ s

/-- **[BDKDE11, §3], p. 5**: for `(λ, p) ∈ ℂ × ℕ₀`, `V*_{λ,p}∂ = −2πT*_{λ−1,p}`. -/
theorem section_3_dirac_right {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordDiracRight (fun ℓ => sphericalVStarCoord m p P b ℓ s) = fun ℓ =>
      (-(2 * Real.pi : ℂ)) • sphericalTStarDual m p P b ℓ (s - 1) :=
  hP.cliffordDiracRight_sphericalVStar hb hm s

/-- **[BDKDE11, §3], p. 5**: for `λ ≠ −m − 2p + 1`,
`∂V*_{λ,p} = 2π/(λ + m + 2p − 1) ((m − 2)T*_{λ−1,p} + (λ − 1)W*_{λ−1,p})`. -/
theorem section_3_dirac_left {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {s : ℂ} (hs : s ≠ -m - 2 * p + 1) :
    cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P euclideanCliffordGenerator ℓ s) =
      fun ℓ => (2 * Real.pi / (s + m + 2 * p - 1) : ℂ) •
        (((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (s - 1) +
          (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) :=
  hP.cliffordDiracLeft_sphericalVStar hm hs

/-- **[BDKDE11, §3], p. 5**, in the entire form: for every `λ`,
`(λ + m + 2p − 1)∂V*_{λ,p} = 2π((m − 2)T*_{λ−1,p} + (λ − 1)W*_{λ−1,p})`. -/
theorem section_3_dirac_left_entire {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (s + m + 2 * p - 1) •
        cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P euclideanCliffordGenerator ℓ s) ℓ =
      (2 * Real.pi : ℂ) • (((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ
        (s - 1) + (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) :=
  hP.cliffordDiracLeft_sphericalVStar_mul hm s ℓ

/-- **[BDKDE11, §3], p. 6**: `∂V_{−m−2p+1,p} = lim_{λ→−m−2p+1} ((m − 2)T_{λ−1,p} +
(λ − 1)W_{λ−1,p})`, on test functions, coordinate `ℓ`, `∂V_{−m−2p+1,p} = ∂V*_{−m−2p+1,p}/π`. -/
theorem section_3_dirac_left_limit {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - 1) * weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) + ((m : ℂ) - 2) *
          weightedFinitePartCont m (p % 2) (weightT P euclideanCliffordGenerator ℓ) φ
            (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p + 1))
      (𝓝 (cliffordDiracLeft
        (fun ℓ => sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (-m - 2 * p + 1)) ℓ
          (testSchwartz hφ hcs) / Real.pi)) :=
  hP.tendsto_sphericalW_add_sphericalT_cliffordDiracLeft hφ hcs hm ℓ

/-- **[BDKDE11, §3], p. 6**: `∂V*_{−m−2p+1,p} = π((m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p}) +
2πW*_{−m−2p,p}`, on test functions, coordinate `ℓ`. -/
theorem section_3_dirac_left_exceptional {m p : ℕ} (hm : 0 < m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P euclideanCliffordGenerator ℓ
        (-m - 2 * p + 1)) ℓ (testSchwartz hφ hcs) =
      Real.pi * (((m : ℂ) - 2) * (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - 2 * p) φ) : ℂ) -
        ((m : ℂ) + 2 * p) * (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - 2 * p) φ) : ℂ)) +
      2 * Real.pi * sphericalWStarCoord m p P ℓ (-m - 2 * p) (testSchwartz hφ hcs) :=
  hP.cliffordDiracLeft_sphericalVStar_neg hφ hcs hm ℓ

/-- **[BDKDE11, §3], p. 6**: for `(λ, p) ∈ ℂ × ℕ₀`, `xV*_{λ,p} = W*_{λ+1,p}`. -/
theorem section_3_mul_left {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalVStarCoord m p P euclideanCliffordGenerator ℓ s) =
      fun ℓ => sphericalWStarCoord m p P ℓ (s + 1) :=
  hP.cliffordMulLeftX_sphericalVStar hm s

/-- **[BDKDE11, §3], p. 6**: for `(λ, p) ∈ ℂ × ℕ₀`, `V*_{λ,p}x = −T*_{λ+1,p}`. -/
theorem section_3_mul_right {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalVStarCoord m p P b ℓ s) = fun ℓ =>
      -sphericalTStarDual m p P b ℓ (s + 1) :=
  hP.cliffordMulRightX_sphericalVStar hb hm s

/-- **[BDKDE11, §3], p. 6**: `F[V*_{λ,p}] = i^{−p−1}V*_{−λ−m−2p,p}`. -/
theorem section_3_fourier {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) :
    𝓕 (sphericalVStarCoord m p P b ℓ s) =
      ((-Complex.I) ^ (p + 1)) • sphericalVStarCoord m p P b ℓ (-s - m - 2 * p) :=
  hP.fourier_sphericalVStarCoord hb hm ℓ s

/-! ### §4: `W*_{λ,p}`, pp. 7–8 -/

/-- **[BDKDE11, §4], p. 7**: `W*_{λ,p} = π^{(λ+m)/2+p}W_{λ,p}/Γ((λ+m)/2+p)` for every real
`λ ≠ −m − 2p − 2l`, coordinate `ℓ`. -/
theorem section_4_definition {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalWStarCoord m p P ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (ℓ (sphericalMonogenicW m p P s φ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_of_ne hφ hcs hm ℓ hs

/-- **[BDKDE11, §4], p. 7**: `W*_{−m−2p−2l,p} = (−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+2}(p + l + 1)!
Γ(m/2 + p + l + 1)) xP_px∂^{2p+2l+2}δ`, coordinate `ℓ`. -/
theorem section_4_definition_exceptional {m p : ℕ} (hm : 0 < m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalWStarCoord m p P ℓ (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 2) * ((p + l + 1).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) :
          ℝ) : ℂ) * (((-1) ^ (p + l + 1) *
            hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_exceptional' hφ hcs hm ℓ l

/-- **[BDKDE11, §4, Note], p. 7**: `W*_λ = −T*_λ`, since `W_λ = r^{λ−2}x x = −r^λ = −T_λ` away from
the origin (so the definition of `W*_λ`, p. 7, is that of `−T*_λ`, §1). -/
theorem section_4_note {m : ℕ} {x : EuclideanPoint m} (hx : x ≠ 0) (s : ℝ) :
    euclideanNorm x ^ (s - 2) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -(euclideanNorm x ^ s • (1 : EuclideanCliffordAlgebra m)) :=
  rpow_smul_ι_mul_ι hx s

/-- **[BDKDE11, §4], p. 7**: for `λ ≠ −m − 2l + 2`, `l = 0, …, p`, `W*_{λ,p} = −π^{p+1}
Γ((λ + m)/2 − 1)/Γ((λ + m)/2 + p) xP_px W*_{λ−2}`, `W*_{λ−2} = −T*_{λ−2}`, coordinate `ℓ`. -/
theorem section_4_relation {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : ∀ l : ℕ, l ≤ p → s ≠ -m - 2 * l + 2) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    sphericalWStarCoord m p P ℓ s φ = -((Real.pi : ℂ) ^ (p + 1) / pochC ((s + m) / 2 - 1) (p + 1)) *
      -tStar (EuclideanSpace ℝ (Fin m)) (s - 2)
        (schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ) :=
  hP.sphericalWStarCoord_eq_tStar hm ℓ hs φ

/-- **[BDKDE11, §4], p. 7**, the relation for every `λ`:
`((λ + m)/2 − 1)_{p+1} W*_{λ,p} = π^{p+1} xP_px T*_{λ−2}`, coordinate `ℓ`. -/
theorem section_4_relation_entire {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    pochC ((s + m) / 2 - 1) (p + 1) * sphericalWStarCoord m p P ℓ s φ =
      (Real.pi : ℂ) ^ (p + 1) * tStar (EuclideanSpace ℝ (Fin m)) (s - 2)
        (schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ) :=
  hP.pochC_mul_sphericalWStarCoord' hm ℓ s φ

/-- **[BDKDE11, §4], p. 7**: `∂W*_{λ,p} = −(m − 2)U*_{λ−1,p} − (λ + m + 2p)V*_{λ−1,p}`. -/
theorem section_4_dirac_left {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordDiracLeft (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-((m : ℂ) - 2)) • sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (s - 1) -
        (s + m + 2 * p) • sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (s - 1) :=
  hP.cliffordDiracLeft_sphericalWStar hm s

/-- **[BDKDE11, §4], p. 7**: `W*_{λ,p}∂ = −(λ + m + 2p)U*_{λ−1,p} − (m − 2)V*_{λ−1,p}`. -/
theorem section_4_dirac_right {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordDiracRight (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-(s + m + 2 * p)) • sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (s - 1) -
        ((m : ℂ) - 2) • sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (s - 1) :=
  hP.cliffordDiracRight_sphericalWStar hm s

/-- **[BDKDE11, §4], p. 7**: `xW*_{λ,p} = −(λ + m + 2p)/(2π) V*_{λ+1,p}`. -/
theorem section_4_mul_left {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-(s + m + 2 * p) / (2 * Real.pi)) •
        sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (s + 1) :=
  hP.cliffordMulLeftX_sphericalWStar hm s

/-- **[BDKDE11, §4], p. 7**: `W*_{λ,p}x = −(λ + m + 2p)/(2π) U*_{λ+1,p}`. -/
theorem section_4_mul_right {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-(s + m + 2 * p) / (2 * Real.pi)) •
        sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (s + 1) :=
  hP.cliffordMulRightX_sphericalWStar hm s

/-- **[BDKDE11, §4], p. 8, Extra**: `lim_{λ→−m−2p} xW_{λ,p} = −V_{−m−2p+1,p}` on test functions,
coordinate `ℓ`, `V_{−m−2p+1,p} = V*_{−m−2p+1,p}/π`. -/
theorem section_4_extra_left {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightW P (ℓ ∘ₗ LinearMap.mulLeft ℝ (euclideanCliffordGenerator j))) (fun y => y j * φ y)
          (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (-(sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (-m - 2 * p + 1)
        (testSchwartz hφ hcs)) / Real.pi)) :=
  hP.tendsto_cliffordMulLeftX_sphericalW hφ hcs hm ℓ

/-- **[BDKDE11, §4], p. 8, Extra**: `lim_{λ→−m−2p} W_{λ,p}x = −U_{−m−2p+1,p}` on test functions,
coordinate `ℓ`, `U_{−m−2p+1,p} = U*_{−m−2p+1,p}/π`. -/
theorem section_4_extra_right {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightW P (ℓ ∘ₗ LinearMap.mulRight ℝ (euclideanCliffordGenerator j))) (fun y => y j * φ y)
          (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (-(sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (-m - 2 * p + 1)
        (testSchwartz hφ hcs)) / Real.pi)) :=
  hP.tendsto_cliffordMulRightX_sphericalW hφ hcs hm ℓ

/-- **[BDKDE11, §4], p. 8**: for `λ ≠ 0`, `F[W*_{λ,p}] = i^{−p−2}(1/λ)((m − 2)T*_{−λ−m−2p,p} −
(λ + m + 2p)W*_{−λ−m−2p,p})`, coordinate `ℓ`. -/
theorem section_4_fourier {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : s ≠ 0) :
    𝓕 (sphericalWStarCoord m p P ℓ s) = ((-Complex.I) ^ (p + 2) * s⁻¹) •
      (((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-s - m - 2 * p) -
        (s + m + 2 * p) • sphericalWStarCoord m p P ℓ (-s - m - 2 * p)) :=
  hP.fourier_sphericalWStarCoord hm ℓ hs

end CliffordAnalysis.BDKDE11
