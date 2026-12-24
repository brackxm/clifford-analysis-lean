/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianPolynomialPrimitive
public import ClassicalAnalysis.PotentialTheory.TeodorescuSmooth
public import CliffordAnalysis.FunctionTheory.ConjugatePrimitive
public import CliffordAnalysis.FunctionTheory.HarmonicPotentialField
public import CliffordAnalysis.Hermitian.ConjugatePair
public import ClassicalAnalysis.DiracWeyl.ConjugatePairExistence
public import CliffordAnalysis.Hermitian.DbarPoincare

/-!
# [BDeSLS13]: On primitives and conjugate harmonic pairs in Hermitean Clifford analysis

F. Brackx, H. De Schepper, R. Lávička and V. Souček, "On primitives and conjugate harmonic pairs in
Hermitean Clifford analysis," *Complex Anal. Oper. Theory* **7** (2013), no. 5, 1583–1607,
DOI 10.1007/s11785-012-0278-y (online 2012; bibliographic data from Crossref). Read on the authors'
version in the corpus (TeX source and its PDF, 21 pp., 2011-09-14), whose pages the docstrings cite
and whose numbering they follow: one counter per kind, with the primed companions 2', 4', 5'–9'
and two statements numbered Lemma 3 and two Theorem 5 (pp. 7 and 13, pp. 10 and 11).

The setting of §§3 and 6: the paper's `n` is `n + 1` here, the singled-out Witt pair
`𝔣ₙ`, `𝔣ₙ†` is `𝔣_L`, `𝔣_L†` (`L = Fin.last n`), and `∂̃_z = ∑_{j<n} 𝔣ⱼ†∂_{zⱼ}`,
`∂̃_z† = ∑_{j<n} 𝔣ⱼ∂_{z̄ⱼ}`, `z̃`, `z̃†` are `hDiracTilde`, `hDiracDaggerTilde`, `hzTilde`,
`hzDaggerTilde` of a Hermitean Dirac–Weyl system (`ClassicalAnalysis/DiracWeyl/HermitianConjugatePair.lean`);
`∂_{zₙ}`, `∂_{z̄ₙ}` are `dz L`, `dzc L`. §5's polynomials are `ℂ[z, zᶜ] ⊗ A` (`hPolyDW 𝔊`), with
`P^{(r)}_{a,b}` the space `hPolySpin 𝔊 a b (n − r)` of [BDeSLS10].

Where the formal statement departs from the paper:

* §§3, 4 and 6 are stated in any module on which the Hermitean Dirac–Weyl system acts, the smooth
  `ℂ_{2n}`-valued functions on `ℝ^{2n}` (`smoothDiracWeylC`) among them, so for `Ω = ℂⁿ`; the
  value space `⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I` is read as `𝔣_L g = 0`, which it implies; "`h(zₙ, z̃, z̃†)`
  does not depend on `z̄ₙ`" as `∂_{z̄ₙ} h = 0`, and harmonicity through `Δ = 4(∂_z∂_z† + ∂_z†∂_z)`;
* Theorem 3 is stated from the solutions `G¹`, `h¹` of its system together with `∂̃_z† G¹ = 0`,
  which the paper derives "seen the values taken by the function `G¹`" (p. 8) and which holds for
  the Pompeiu solution `G¹ = T(−∂̃_z† g⁰)` but not for every solution of `∂_{z̄ₙ} G¹ = −∂̃_z† g⁰`;
  the paper's "there are solutions … moreover" is read existentially;
* Theorem 4 is stated with `∂̃_z G⁰ = 0`; as printed, for every solution `G⁰` of
  `∂_{zₙ} G⁰ = ∂̃_z g¹`, it fails (`theorem_4_printed`); Theorem 9' with the equation
  `∂̃_z†∂̃_z V = −∂_{z̄ₙ} g¹ − ∂̃_z†∂̃_z F⁰`; as printed, with `+∂_{z̄ₙ} g¹`, it fails
  (`theorem_9_prime_printed`); the paper's example has `∂_{z̄₃} g¹ = 0`, where the two agree;
* Corollaries 1–3 are stated from the chains of primitives, (v)–(vi) and Corollary 3's (i)–(iii)
  following from (i)–(iv) and from Corollaries 1–2; Theorems 8 and 8' are stated for `1 ≤ r` and
  `r + 1 ≤ n`, the spaces `S^{(r−1)}`, `S^{(r+1)}` being `{0}` otherwise, and for `A` with a basis in
  which the generators are skew (`ℂ_{2n}`), as [BDeSLS10]'s Fischer decomposition they use;
* Theorem 1 and Remark 1 are [BDS02, Theorem 1, Remark 5] and stated as `Literature/BrackxEtAl2002ConjugateHarmonic.lean`
  states them: in the CK model with `e₀` read as the identity, the potential
  `H = ∫_{X₀*}^{X₀} u dt − h` with `Δh = ∂_{X₀}u(X₀*, ·)` on `Ω̃`, Definition 1's normality as the
  hypothesis on the slices.

* Lemmas 1 and 3 are stated on `ℝ² ≅ ℂ`, `z = p₀ + i p₁`, with `dw̄ ∧ dw = 2i dV` and
  `dw ∧ dw̄ = −2i dV`, `∂_z = ½(∂_{p₀} − i∂_{p₁})`, `∂_{z̄} = ½(∂_{p₀} + i∂_{p₁})` and
  `ΔF̃ = ∂²_{p₀}F̃ + ∂²_{p₁}F̃`; Lemma 1 with the kernel `1/(w̄ − z̄)`: as printed, with `1/(w − z̄)`, it
  fails (`lemma_1_printed`); its "`Ω₀ ⊂ Ω` with `Ω̄` compact" is read as `Ω̄₀`, Lemma 2's
  hypothesis;
* Theorem 2 is stated in the CK model as Theorem 1, `ē₀∂̲` read as the spatial `D`; Lemma 2 in
  `Cl_{0,m+1}` on `ℝ^{m+1}`, `m + 1 ≥ 2`, `ē₀ = −e₀`, `D̄ = −∂e₀` read as `F ↦ −∂(e₀F)` and the
  kernel `E(X) = (X₀ + ē₀X̲)/(a_{m+1}|X|^{m+1})` as `e₀E_∂(X)`, `E_∂` the fundamental solution of
  `∂` (`conjugateTeodorescu`), with the argument `X − Y`: as printed, with `Y − X`, `D̄F̃ = −f`
  (`lemma_2_printed`); harmonic is mathlib's `HarmonicOnNhd` of the coordinates;
* §4's complex differential forms are the forms of `FormCalculus` on `ℝ^{2n}` in a ring with
  `Algebra ℂ R`, `dzⱼ = dxⱼ + i dyⱼ` and `∂_{zⱼ}⌋ = ½(∂_{xⱼ}⌋ − i∂_{yⱼ}⌋)`
  (`ClassicalAnalysis/DiracWeyl/HermitianComplexForms.lean`); the identification of pp. 12–14 is
  stated for coefficients in any `ℂ`-module with a Weyl system on `ℝ^{2n}` (the smooth functions,
  the polynomials), the forms being `N ⊗ ⋀ℂ^{2n}` (`extFormCalculus`) and the spinor space
  `𝕊ₙ = ⋀†(𝔣₁†, …, 𝔣ₙ†) I` its Fock realization `⋀ℂⁿ`, `𝔣ⱼ† = wⱼ ∧`, `𝔣ⱼ = wⱼ*⌋`, `I = 1`
  (`fockDiracWeyl`); `F ↦ F̃` is the algebra map of `wⱼ ↦ −½dzⱼ` (`formsOfSpinors`), on all of
  `𝕊ₙ` rather than one `𝕊ₙ^{(r)}` at a time. As printed, `(∂_z F)~ = (−2)∂F̃` holds only where
  `∂_z F = 0` (`section_4_dictionary_printed`); the paper's own previous lines give the factor
  `−½`. In the line computing `∂*F̃` the coefficient `∂_{zⱼ}φ` is `∂_{z̄ⱼ}φ`, as the definition of
  `∂*` gives; the result `(∂_z† F)~ = ∂*F̃` stands.

* Theorems 4', 5 (both), 5', 6, 6', 7, 7' and the existence parts of Corollaries 1–3 are stated
  with "`Ω` pseudoconvex" read as "`Ω` an open polydisc of positive radii or `ℂⁿ`"
  (`PolydiscOrUniv`), where the `∂̄`-problem is solved by Hörmander's Theorem 2.3.3
  (`ClassicalAnalysis/SeveralComplex/PolydiscExhaustion.lean`) and Poisson's equation by
  `lapSurj`; a `(p, q)`-form is the family of its coefficients `ω_{J,K}` of `dz_J ∧ dz̄_K`, smooth
  on `Ω` and set to `0` off it (`BiForm`, `ClassicalAnalysis/SeveralComplex/BigradedForms.lean`),
  with `∂`, `∂̄`, `∂*`, `∂̄*` by their coordinate formulas; a smooth `𝕊ₙ`-valued function is an
  element of `smoothOn Ω ⊗ ⋀ℂⁿ` with the Hermitean Dirac–Weyl system of `fockDiracWeyl`
  (`smoothFockDW`), `𝕊ₙ^{(r)}`-valued meaning `∑ 𝔣ⱼ†𝔣ⱼ F = r F`; Theorems 6, 6' are stated with
  `q − 1`, `p − 1` read as `q`, `p`, and with `q < n`, `p < n` (for `q = n`, resp. `p = n`, the
  solution would be `0`); Theorem 7 for `r ≥ 1` and Theorem 7' for `r < n`, Corollaries 1 and 2 for
  `1 ≤ r ≤ n`, resp. `r < n`, and Corollary 3 for `1 ≤ r < n`, as Theorems 8, 8' above (the spaces
  `𝕊ₙ^{(r−1)}`, `𝕊ₙ^{(r+1)}` being `{0}` otherwise).

* The existence parts of Theorems 3, 9 and 9' are stated on a polydisc `D = ∏ⱼ B(cⱼ, Rⱼ)` of
  `ℂⁿ` (here `ℂ^{n+1}`, `n ≥ 1`) and on every concentric `Ω₀ = ∏ⱼ B(cⱼ, R'ⱼ)`, `0 < R'ⱼ < Rⱼ`:
  Theorem 3's `Ω₀ = Ωₙ × Ω̃` with `Ω̄₀ ⊂ Ω` is read with `Ωₙ` a disc and `Ω̃` a polydisc
  (pseudoconvex, not strictly), and Theorems 9 and 9', stated on an `Ω` with simply connected
  `zₙ`-slices and pseudoconvex `z̃`-slices, are read on such an `Ω₀` (the potential exists on `Ω₀`);
  `g⁰` restricted to `Ω₀` is `fockRestrict`. They are stated for `g⁰` (resp. `g¹`)
  `𝕊^{(r)}`-valued with `r ≥ 1` (resp. `r < n`): as printed, for every `g⁰` (resp. `g¹`) with
  values in `⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`, they fail for `g⁰ = zₙI` (resp. `g¹ = z̄ₙ𝔣₁† ⋯ 𝔣ₙ₋₁†I`)
  (`theorem_3_existence_printed`, `theorem_9_existence_printed`,
  `theorem_9_prime_existence_printed`).

Not stated: Lemmas 2', 3 (p. 11) and 4, which name the Koppelman–Leray transform of a strictly
pseudoconvex set and its bounded solutions (Henkin–Leiterer; not formalized). The general
pseudoconvex `Ω` of Theorems 4'–7', Corollaries 1–3 and the existence parts of Theorems 3, 9 and 9'
is not formalized either.

The section *Errata* states the printed forms that fail; the reader guide's
errata list them with the corrected forms.

This file is [BDeSLS13]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set InnerProductSpace ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem
open scoped ContDiff

namespace CliffordAnalysis.BDeSLS13

/-! ## §1: the Euclidean conjugate harmonics, recalled (pp. 2–3) -/

/-- **[BDeSLS13, Definition 1 and Theorem 1], p. 3**: on an `e₀`-normal region `Ω` with `X₀*`, an
`R_{0,m}`-valued harmonic `u` has the harmonic potential `H = ∫_{X₀*}^{X₀} u dt − h`
(`Δh = ∂_{X₀}u(X₀*, ·)` on `Ω̃`) with (i) `v = −∂H` conjugate harmonic to `u` and (ii)
`f = u + e₀v = ∂̄e₀H` monogenic. -/
theorem theorem_1 {m : ℕ} (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian h x = smoothCKTimeDerivative U (x₀s, x)) :
    HarmonicOnNhd (ckCoordinates (fun p => (euclideanCliffordCoordinateEquiv m).symm
        (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2) ∘ ckSpaceEquiv m)
        (ckSpaceEquiv m ⁻¹' Ω) ∧
      (HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac (fun q =>
        (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
          h q.2) p) ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
      ∀ p ∈ Ω,
        smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p) p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p) p + smoothCKTimeDerivative U p = 0) ∧
      SmoothCKMonogenicOnNhd (fun p => U p + -smoothCKSpatialDirac (fun q =>
        (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
          h q.2) p) Ω :=
  ⟨harmonicOnNhd_ckTimePotential hm hΩ hnormal hU hh hΔ,
    (ckTimePotential_conjugate hm hΩ hnormal hU hh hΔ).1,
    (ckTimePotential_conjugate hm hΩ hnormal hU hh hΔ).2.1⟩

/-- **[BDeSLS13, Remark 1], p. 3**: with `u`, `H`, `v` as in Theorem 1, `u = ∂_{X₀}H`,
`v = −∂H = ∑ⱼ eⱼ(−∂_{Xⱼ}H)`, and `F* = grad H` satisfies `div F* = 0` and `curl F* = 0`: a system
of conjugate harmonics in the sense of Stein–Weiss; `u + e₀v = ∂̄e₀H`. -/
theorem remark_1 {m : ℕ} (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian h x = smoothCKTimeDerivative U (x₀s, x))
    {H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hH : H = fun q => (euclideanCliffordCoordinateEquiv m).symm
      (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) - h q.2) :
    (∀ v, ContDiffOn ℝ ∞ (ckCoordinates (ckDirDeriv H (ckDirection v))) Ω) ∧
      (∀ p ∈ Ω, ∑ v, ckDirDeriv (ckDirDeriv H (ckDirection v)) (ckDirection v) p = 0) ∧
      (∀ p ∈ Ω, ∀ v w, ckDirDeriv (ckDirDeriv H (ckDirection v)) (ckDirection w) p =
        ckDirDeriv (ckDirDeriv H (ckDirection w)) (ckDirection v) p) ∧
      ∀ p ∈ Ω, U p = ckDirDeriv H (ckDirection none) p ∧
        -smoothCKSpatialDirac H p = -∑ j, CliffordAlgebra.ι (euclideanQuadraticForm m)
          (standardBasisVector j) * ckDirDeriv H (ckDirection (some j)) p ∧
        U p + -smoothCKSpatialDirac H p = smoothCKConjugateDirac H p :=
  ckTimePotential_steinWeiss hm hΩ hnormal hU hh hΔ hH

/-- **[BDeSLS13, Lemma 1], p. 2**, with the kernel `1/(w̄ − z̄)` (`lemma_1_printed`): for `f`
holomorphic in `Ω` and `Ω₀` with `Ω̄₀` compact and contained in `Ω`,
`F̃(z) = (1/2πi) ∫_{Ω₀} f(w)/(w̄ − z̄) dw ∧ dw̄`, `dw ∧ dw̄ = −2i dV`, is a harmonic primitive of `f`
in `Ω₀`: `C^∞` there, `∂_z F̃ = f` and `ΔF̃ = 0`. -/
theorem lemma_1 {Ω Ω₀ : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀)
    (hc : IsCompact (closure Ω₀)) (hsub : closure Ω₀ ⊆ Ω) {f : ℂ → ℂ}
    (hf : ∀ p ∈ Ω, DifferentiableAt ℂ f (p 0 + p 1 * Complex.I)) :
    ContDiffOn ℝ ∞ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
        (f (q 0 + q 1 * Complex.I) / (starRingEnd ℂ (q 0 + q 1 * Complex.I) -
          starRingEnd ℂ (p 0 + p 1 * Complex.I)))) Ω₀ ∧
      ∀ p ∈ Ω₀,
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * Complex.I) / (starRingEnd ℂ (q 0 + q 1 * Complex.I) -
              starRingEnd ℂ (p 0 + p 1 * Complex.I)))) p (Pi.single 0 1) -
          Complex.I * fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * Complex.I) / (starRingEnd ℂ (q 0 + q 1 * Complex.I) -
              starRingEnd ℂ (p 0 + p 1 * Complex.I)))) p (Pi.single 1 1)) =
            f (p 0 + p 1 * Complex.I) ∧
        fderiv ℝ (fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * Complex.I) / (starRingEnd ℂ (q 0 + q 1 * Complex.I) -
              starRingEnd ℂ (p 0 + p 1 * Complex.I))))) p (Pi.single 0 1) (Pi.single 0 1) +
          fderiv ℝ (fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * Complex.I) / (starRingEnd ℂ (q 0 + q 1 * Complex.I) -
              starRingEnd ℂ (p 0 + p 1 * Complex.I))))) p (Pi.single 1 1) (Pi.single 1 1) = 0 :=
  conjugatePompeiu_spec hΩ hΩ₀ hc hsub hf

/-- **[BDeSLS13, Theorem 2], p. 3**: on an `e₀`-normal region `Ω` with `X₀*`, for `f` monogenic in
`Ω` and `g` with `Δg = f(X₀*, ·)` on `Ω̃`, `F = ½ ∫_{X₀*}^{X₀} f(t, ·) dt + ½ ē₀∂̲g` is a monogenic
primitive of `f`: `DF = 0` and `D̄F = f` (in the CK model, `ē₀∂̲` the spatial `D`). -/
theorem theorem_2 {n : ℕ} {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {x₀s : ℝ}
    (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothCKMonogenicOnNhd f Ω) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordSmoothOn g (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian g x = f (x₀s, x)) :
    SmoothCKMonogenicOnNhd (fun p => (1 / 2 : ℝ) • ((euclideanCliffordCoordinateEquiv (n + 1)).symm
        (∫ t in x₀s..p.1, ckCoordinates f (t, p.2)) + smoothDirac g p.2)) Ω ∧
      ∀ p ∈ Ω, smoothCKConjugateDirac (fun p => (1 / 2 : ℝ) •
        ((euclideanCliffordCoordinateEquiv (n + 1)).symm
          (∫ t in x₀s..p.1, ckCoordinates f (t, p.2)) + smoothDirac g p.2)) p = f p :=
  smoothCKMonogenicOnNhd_ckPrimitive hΩ hnormal hf hg hΔ

/-- **[BDeSLS13, Lemma 2], p. 3**, with the kernel `E(X − Y)` (`lemma_2_printed`): for `f`
monogenic in `Ω ⊆ ℝ^{m+1}` and a bounded open `Ω₀` with `Ω̄₀` compact in `Ω`,
`F̃(X) = ∫_{Ω₀} E(X − Y) f(Y) dV_Y`, `E(X) = (X₀ + ē₀X̲)/(a_{m+1}|X|^{m+1}) = e₀E_∂(X)`, is a
harmonic primitive of `f` in `Ω₀`: `ΔF̃ = 0` and `D̄F̃ = −∂(e₀F̃) = f`. -/
theorem lemma_2 {n : ℕ} (hn : 2 ≤ n + 1) {Ω Ω₀ : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hΩ₀ : IsOpen Ω₀) (hc : IsCompact (closure Ω₀)) (hsub : closure Ω₀ ⊆ Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) :
    CliffordSmoothOn (conjugateTeodorescu Ω₀ f) Ω₀ ∧
      HarmonicOnNhd (cliffordCoordinatesL2 (conjugateTeodorescu Ω₀ f))
        (euclideanSpaceEquiv (n + 1) ⁻¹' Ω₀) ∧
      ∀ x ∈ Ω₀, -smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
        (standardBasisVector 0) * conjugateTeodorescu Ω₀ f y) x = f x :=
  conjugateTeodorescu_spec hn hΩ hΩ₀ hc hsub hf

/-! ## §3: Hermitean conjugate pairs (pp. 5–9) -/

section Pairs

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + 1 + (n + 1)))

/-- **[BDeSLS13, §3], p. 6**: `z = z̃ + 𝔣ₙzₙ`, `z† = z̃† + 𝔣ₙ†z̄ₙ`, `∂_z = ∂̃_z + 𝔣ₙ†∂_{zₙ}`,
`∂_z† = ∂̃_z† + 𝔣ₙ∂_{z̄ₙ}`. -/
theorem section_3_splitting :
    S.hz = S.hzTilde + S.witt (Fin.last n) * S.zCoord (Fin.last n) ∧
      S.hzDagger = S.hzDaggerTilde + S.wittDagger (Fin.last n) * S.zcCoord (Fin.last n) ∧
      S.hDirac = S.hDiracTilde + S.wittDagger (Fin.last n) * S.dz (Fin.last n) ∧
      S.hDiracDagger = S.hDiracDaggerTilde + S.witt (Fin.last n) * S.dzc (Fin.last n) :=
  ⟨S.hz_eq_tilde, S.hzDagger_eq_tilde, S.hDirac_eq_tilde, S.hDiracDagger_eq_tilde⟩

/-- **[BDeSLS13, Definition 2 and (3.1)–(3.4)], p. 6**: for `g⁰`, `g¹` with values in
`⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`, `(g⁰, g¹)` is a Hermitean conjugate pair (`g⁰ + 𝔣ₙ†g¹` `h`-monogenic) iff
`∂̃_z g⁰ = 0`, `∂_{zₙ} g⁰ − ∂̃_z g¹ = 0`, `∂̃_z† g⁰ + ∂_{z̄ₙ} g¹ = 0`, `∂̃_z† g¹ = 0`. -/
theorem definition_2 {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h₁ : S.witt (Fin.last n) g₁ = 0) :
    (S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = 0 ∧
        S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) = 0) ↔
      S.hDiracTilde g₀ = 0 ∧ S.dz (Fin.last n) g₀ - S.hDiracTilde g₁ = 0 ∧
        S.hDiracDaggerTilde g₀ + S.dzc (Fin.last n) g₁ = 0 ∧ S.hDiracDaggerTilde g₁ = 0 :=
  S.hMonogenic_pair_iff h₀ h₁

/-- **[BDeSLS13, §3 (a)], p. 6**: the components of a Hermitean conjugate pair are harmonic. -/
theorem section_3_a {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h₁ : S.witt (Fin.last n) g₁ = 0)
    (hg : S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = 0 ∧
      S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) = 0) :
    S.laplacian g₀ = 0 ∧ S.laplacian g₁ = 0 :=
  S.laplacian_pair_eq_zero h₀ h₁ hg

/-- **[BDeSLS13, §3 (b)–(c)], p. 6**: `g⁰ ∈ Ker ∂̃_z`, and `g⁰ ∈ Ker ∂̃_z†` iff `g¹` does not
depend on `z̄ₙ`; `g¹ ∈ Ker ∂̃_z†`, and `g¹ ∈ Ker ∂̃_z` iff `g⁰` does not depend on `zₙ`. -/
theorem section_3_b_c {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h₁ : S.witt (Fin.last n) g₁ = 0)
    (hg : S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = 0 ∧
      S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) = 0) :
    (S.hDiracTilde g₀ = 0 ∧ (S.hDiracDaggerTilde g₀ = 0 ↔ S.dzc (Fin.last n) g₁ = 0)) ∧
      (S.hDiracDaggerTilde g₁ = 0 ∧ (S.hDiracTilde g₁ = 0 ↔ S.dz (Fin.last n) g₀ = 0)) :=
  S.observations_b_c h₀ h₁ hg

/-- **[BDeSLS13, (3.5)–(3.6)], p. 7**: from (3.2)–(3.3),
`∂̃_z∂̃_z† g⁰ + ∂_{zₙ}∂_{z̄ₙ} g⁰ = [∂̃_z∂̃_z† + (𝔣ₙ∂_{z̄ₙ})(𝔣ₙ†∂_{zₙ})] g⁰ = 0` and
`∂̃_z†∂̃_z g¹ + ∂_{zₙ}∂_{z̄ₙ} g¹ = [∂̃_z†∂̃_z + (𝔣ₙ∂_{z̄ₙ})(𝔣ₙ†∂_{zₙ})] g¹ = 0`. -/
theorem display_3_5_3_6 {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h₁ : S.witt (Fin.last n) g₁ = 0) (h32 : S.dz (Fin.last n) g₀ - S.hDiracTilde g₁ = 0)
    (h33 : S.hDiracDaggerTilde g₀ + S.dzc (Fin.last n) g₁ = 0) :
    (S.hDiracTilde (S.hDiracDaggerTilde g₀) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₀) = 0 ∧
      S.hDiracTilde (S.hDiracDaggerTilde g₀) + S.witt (Fin.last n) (S.dzc (Fin.last n)
        (S.wittDagger (Fin.last n) (S.dz (Fin.last n) g₀))) = 0) ∧
    (S.hDiracDaggerTilde (S.hDiracTilde g₁) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₁) = 0 ∧
      S.hDiracDaggerTilde (S.hDiracTilde g₁) + S.witt (Fin.last n) (S.dzc (Fin.last n)
        (S.wittDagger (Fin.last n) (S.dz (Fin.last n) g₁))) = 0) :=
  ⟨S.display_3_5 h₀ h32 h33, S.display_3_6 h₁ h32 h33⟩

/-- **[BDeSLS13, (3.7)], p. 7**: for `g⁰ ∈ Ker ∂̃_z`,
`¼Δg⁰ = (∂̃_z∂̃_z† + 𝔣ₙ𝔣ₙ†∂_{z̄ₙ}∂_{zₙ}) g⁰`, which (3.5) makes `0`. -/
theorem display_3_7 {g₀ : M} (h₀ : S.witt (Fin.last n) g₀ = 0) (h31 : S.hDiracTilde g₀ = 0) :
    (1 / 4 : ℂ) • S.laplacian g₀ = S.hDiracTilde (S.hDiracDaggerTilde g₀) +
      S.witt (Fin.last n) (S.wittDagger (Fin.last n) (S.dzc (Fin.last n)
        (S.dz (Fin.last n) g₀))) :=
  S.display_3_7 h₀ h31

/-- **[BDeSLS13, §3, the Problem], p. 7**: it has no unique solution: adding to `g¹` a `k` with
`𝔣ₙ†k` `h`-monogenic keeps a Hermitean conjugate pair. -/
theorem section_3_problem {g₀ g₁ k : M}
    (hg : S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = 0 ∧
      S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) = 0)
    (hk : S.hDirac (S.wittDagger (Fin.last n) k) = 0 ∧
      S.hDiracDagger (S.wittDagger (Fin.last n) k) = 0) :
    S.hDirac (g₀ + S.wittDagger (Fin.last n) (g₁ + k)) = 0 ∧
      S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) (g₁ + k)) = 0 :=
  S.hMonogenic_pair_add hg hk

/-- **[BDeSLS13, after (3.9)–(3.10)], p. 8**: with `∂_{z̄ₙ} G¹ = −∂̃_z† g⁰` and (3.5),
`∂_{z̄ₙ}∂_{zₙ} g⁰ − ∂_{z̄ₙ}∂̃_z G¹ = ∂_{z̄ₙ}∂_{zₙ} g⁰ + ∂̃_z∂̃_z† g⁰ = 0`. -/
theorem display_3_9 {g₀ G₁ : M}
    (h35 : S.hDiracTilde (S.hDiracDaggerTilde g₀) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₀) = 0)
    (hG : S.dzc (Fin.last n) G₁ = -S.hDiracDaggerTilde g₀) :
    S.dzc (Fin.last n) (S.dz (Fin.last n) g₀) - S.dzc (Fin.last n) (S.hDiracTilde G₁) =
        S.dzc (Fin.last n) (S.dz (Fin.last n) g₀) + S.hDiracTilde (S.hDiracDaggerTilde g₀) ∧
      S.dzc (Fin.last n) (S.dz (Fin.last n) g₀ - S.hDiracTilde G₁) = 0 :=
  S.display_after_3_9 h35 hG

/-- **[BDeSLS13, Lemma 3], p. 7** ([HL, 1.1.3]): for `G ⊂ ℂ` bounded open and `f` bounded and
`C^∞` on `G`, the Pompeiu transform `T_G f(z) = −(1/2πi) ∫_G f(w)/(w − z) dw̄ ∧ dw`,
`dw̄ ∧ dw = 2i dV` (`planarTeodorescu`), is `C^∞` on `G` and solves `∂_{z̄} T_G f = f`. -/
theorem lemma_3 {G : Set (EuclideanPoint 2)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    {f : EuclideanPoint 2 → ℂ} (hf : ContDiffOn ℝ ∞ f G) (hfb : ∃ C, ∀ p ∈ G, ‖f p‖ ≤ C) :
    ContDiffOn ℝ ∞ (planarTeodorescu G f) G ∧ ∀ p ∈ G,
      (2 : ℂ)⁻¹ * (fderiv ℝ (planarTeodorescu G f) p (Pi.single 0 1) +
        Complex.I * fderiv ℝ (planarTeodorescu G f) p (Pi.single 1 1)) = f p :=
  pompeiu_spec hG hb hf hfb

/-- **[BDeSLS13, Theorem 3], p. 8**, its hypothesis: for `g⁰` with values in
`⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I` in `Ker ∂̃_z`, `g⁰` is harmonic iff
`∂̃_z∂̃_z† g⁰ + ∂_{zₙ}∂_{z̄ₙ} g⁰ = 0`. -/
theorem theorem_3_harmonic {g₀ : M} (h31 : S.hDiracTilde g₀ = 0) :
    S.laplacian g₀ = 0 ↔
      S.hDiracTilde (S.hDiracDaggerTilde g₀) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₀) = 0 :=
  S.laplacian_eq_zero_iff_of_hDiracTilde h31

/-- **[BDeSLS13, Theorem 3], p. 8**: for `g⁰` in `Ker ∂̃_z` and solutions `G¹`, `h¹` of
`∂_{z̄ₙ}G¹ = −∂̃_z† g⁰`, `∂_{z̄ₙ}h¹ = 0`, `∂̃_z h¹ = ∂_{zₙ} g⁰ − ∂̃_z G¹`, `∂̃_z† h¹ = 0` with
`∂̃_z† G¹ = 0` (all with values in `⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`), `g¹ = G¹ + h¹` has (i) `∂̃_z† g¹ = 0`,
`∂̃_z g¹ = ∂_{zₙ} g⁰`, `∂_{z̄ₙ} g¹ = −∂̃_z† g⁰`, (ii) `g¹` harmonic, (iii) `g⁰ + 𝔣ₙ†g¹`
`h`-monogenic. -/
theorem theorem_3 {g₀ G₁ h₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (hG₁ : S.witt (Fin.last n) G₁ = 0) (hh₁ : S.witt (Fin.last n) h₁ = 0)
    (h31 : S.hDiracTilde g₀ = 0) (hG : S.dzc (Fin.last n) G₁ = -S.hDiracDaggerTilde g₀)
    (hhc : S.dzc (Fin.last n) h₁ = 0)
    (hh : S.hDiracTilde h₁ = S.dz (Fin.last n) g₀ - S.hDiracTilde G₁)
    (hhd : S.hDiracDaggerTilde h₁ = 0) (hGd : S.hDiracDaggerTilde G₁ = 0) :
    (S.hDiracDaggerTilde (G₁ + h₁) = 0 ∧ S.hDiracTilde (G₁ + h₁) = S.dz (Fin.last n) g₀ ∧
        S.dzc (Fin.last n) (G₁ + h₁) = -S.hDiracDaggerTilde g₀) ∧
      S.laplacian (G₁ + h₁) = 0 ∧
      (S.hDirac (g₀ + S.wittDagger (Fin.last n) (G₁ + h₁)) = 0 ∧
        S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) (G₁ + h₁)) = 0) :=
  S.conjugatePair_of_system h₀ hG₁ hh₁ h31 hG hhc hh hhd hGd

/-- **[BDeSLS13, Theorem 4], p. 9**, its hypothesis: for `g¹` in `Ker ∂̃_z†`, `g¹` is harmonic iff
`∂̃_z†∂̃_z g¹ + ∂_{zₙ}∂_{z̄ₙ} g¹ = 0`. -/
theorem theorem_4_harmonic {g₁ : M} (h34 : S.hDiracDaggerTilde g₁ = 0) :
    S.laplacian g₁ = 0 ↔
      S.hDiracDaggerTilde (S.hDiracTilde g₁) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₁) = 0 :=
  S.laplacian_eq_zero_iff_of_hDiracDaggerTilde h34

/-- **[BDeSLS13, Theorem 4], p. 9**, with `∂̃_z G⁰ = 0`: for `g¹` in `Ker ∂̃_z†`, `G⁰` with
`∂_{zₙ}G⁰ = ∂̃_z g¹` and `∂̃_z G⁰ = 0`, `h⁰(z̄ₙ, z̃, z̃†) ∈ Ker ∂̃_z` with
`∂̃_z† h⁰ = −∂_{z̄ₙ} g¹ − ∂̃_z† G⁰` (all with values in `⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`), `g⁰ = G⁰ + h⁰` has
(i) `∂̃_z g⁰ = 0`, `∂̃_z† g⁰ = −∂_{z̄ₙ} g¹`, `∂_{zₙ} g⁰ = ∂̃_z g¹`, (ii) `g⁰` harmonic, (iii)
`g⁰ + 𝔣ₙ†g¹` `h`-monogenic. -/
theorem theorem_4 {g₁ G₀ h₀ : M} (h₁ : S.witt (Fin.last n) g₁ = 0)
    (hG₀ : S.witt (Fin.last n) G₀ = 0) (hh₀ : S.witt (Fin.last n) h₀ = 0)
    (h34 : S.hDiracDaggerTilde g₁ = 0) (hG : S.dz (Fin.last n) G₀ = S.hDiracTilde g₁)
    (hGt : S.hDiracTilde G₀ = 0) (hhz : S.dz (Fin.last n) h₀ = 0) (hht : S.hDiracTilde h₀ = 0)
    (hhd : S.hDiracDaggerTilde h₀ = -S.dzc (Fin.last n) g₁ - S.hDiracDaggerTilde G₀) :
    (S.hDiracTilde (G₀ + h₀) = 0 ∧ S.hDiracDaggerTilde (G₀ + h₀) = -S.dzc (Fin.last n) g₁ ∧
        S.dz (Fin.last n) (G₀ + h₀) = S.hDiracTilde g₁) ∧
      S.laplacian (G₀ + h₀) = 0 ∧
      (S.hDirac ((G₀ + h₀) + S.wittDagger (Fin.last n) g₁) = 0 ∧
        S.hDiracDagger ((G₀ + h₀) + S.wittDagger (Fin.last n) g₁) = 0) :=
  S.conjugatePair_of_system' h₁ hG₀ hh₀ h34 hG hGt hhz hht hhd

/-! ## §6: harmonic potentials (pp. 17–19) -/

/-- **[BDeSLS13, (6.1), (6.2), Proposition 1 and the display after it], pp. 17–18**: for `g⁰` in
`Ker ∂̃_z`, `F¹ ∈ Ker ∂̃_z` with `∂_{z̄ₙ}F¹ = −g⁰` and `W(zₙ, z̃, z̃†) ∈ Ker ∂̃_z` with
`∂̃_z∂̃_z† W = ∂_{zₙ} g⁰ − ∂̃_z∂̃_z† F¹` (all with values in `⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`), `H¹ = F¹ + W` has
(a) `∂̃_z∂̃_z† H¹ = ∂_{zₙ} g⁰`, (b) `∂̃_z H¹ = 0`, (c) `∂_{z̄ₙ}H¹ = −g⁰`, (d) `ΔH¹ = 0`, the value
space of `g⁰`, and `g = g⁰ + 𝔣ₙ†∂̃_z† H¹ = −∂_z†[𝔣ₙ†H¹]`, `h`-monogenic. -/
theorem proposition_1 {g₀ F₁ W : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (hF : S.witt (Fin.last n) F₁ = 0) (hW : S.witt (Fin.last n) W = 0)
    (h31 : S.hDiracTilde g₀ = 0) (hFt : S.hDiracTilde F₁ = 0) (hFc : S.dzc (Fin.last n) F₁ = -g₀)
    (hWt : S.hDiracTilde W = 0) (hWc : S.dzc (Fin.last n) W = 0)
    (hWe : S.hDiracTilde (S.hDiracDaggerTilde W) =
      S.dz (Fin.last n) g₀ - S.hDiracTilde (S.hDiracDaggerTilde F₁)) :
    (S.hDiracTilde (S.hDiracDaggerTilde (F₁ + W)) = S.dz (Fin.last n) g₀ ∧
        S.hDiracTilde (F₁ + W) = 0 ∧ S.dzc (Fin.last n) (F₁ + W) = -g₀ ∧
        S.laplacian (F₁ + W) = 0) ∧
      S.witt (Fin.last n) (F₁ + W) = 0 ∧
      g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W)) =
        -S.hDiracDagger (S.wittDagger (Fin.last n) (F₁ + W)) ∧
      (S.hDirac (g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W))) = 0 ∧
        S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W))) = 0) :=
  S.potential_first_kind h₀ hF hW h31 hFt hFc hWt hWc hWe

/-- **[BDeSLS13, Theorem 9], p. 18**: in the setting of Proposition 1, the potential of the first
kind `H¹ = F¹ + W` is (i) harmonic and in `Ker ∂̃_z`, (ii) `g¹ = ∂̃_z† H¹` is conjugate to `g⁰`,
(iii) `g⁰ + 𝔣ₙ†g¹ = −∂_z†(𝔣ₙ†H¹)` is `h`-monogenic. -/
theorem theorem_9 {g₀ F₁ W : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (hF : S.witt (Fin.last n) F₁ = 0) (hW : S.witt (Fin.last n) W = 0)
    (h31 : S.hDiracTilde g₀ = 0) (hFt : S.hDiracTilde F₁ = 0) (hFc : S.dzc (Fin.last n) F₁ = -g₀)
    (hWt : S.hDiracTilde W = 0) (hWc : S.dzc (Fin.last n) W = 0)
    (hWe : S.hDiracTilde (S.hDiracDaggerTilde W) =
      S.dz (Fin.last n) g₀ - S.hDiracTilde (S.hDiracDaggerTilde F₁)) :
    (S.laplacian (F₁ + W) = 0 ∧ S.hDiracTilde (F₁ + W) = 0) ∧
      (S.hDirac (g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W))) = 0 ∧
        S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W))) = 0) ∧
      g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W)) =
        -S.hDiracDagger (S.wittDagger (Fin.last n) (F₁ + W)) :=
  have h := S.potential_first_kind h₀ hF hW h31 hFt hFc hWt hWc hWe
  ⟨⟨h.1.2.2.2, h.1.2.1⟩, h.2.2.2, h.2.2.1⟩

/-- **[BDeSLS13, Theorem 9'], p. 19**, with `∂̃_z†∂̃_z V = −∂_{z̄ₙ} g¹ − ∂̃_z†∂̃_z F⁰`: for `g¹` in
`Ker ∂̃_z†`, `F⁰ ∈ Ker ∂̃_z†` with `∂_{zₙ}F⁰ = g¹` and `V(z̄ₙ, z̃, z̃†) ∈ Ker ∂̃_z†` (all with
values in `⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`), the potential of the second kind `H⁰ = F⁰ + V` is (i)
harmonic and in `Ker ∂̃_z†`, (ii) `g⁰ = ∂̃_z H⁰` is conjugate to `g¹`, (iii)
`g⁰ + 𝔣ₙ†g¹ = ∂_z H⁰` is `h`-monogenic. -/
theorem theorem_9_prime {g₁ F₀ V : M} (h₁ : S.witt (Fin.last n) g₁ = 0)
    (hF : S.witt (Fin.last n) F₀ = 0) (hV : S.witt (Fin.last n) V = 0)
    (h34 : S.hDiracDaggerTilde g₁ = 0) (hFd : S.hDiracDaggerTilde F₀ = 0)
    (hFz : S.dz (Fin.last n) F₀ = g₁) (hVd : S.hDiracDaggerTilde V = 0)
    (hVz : S.dz (Fin.last n) V = 0)
    (hVe : S.hDiracDaggerTilde (S.hDiracTilde V) =
      -S.dzc (Fin.last n) g₁ - S.hDiracDaggerTilde (S.hDiracTilde F₀)) :
    (S.witt (Fin.last n) (F₀ + V) = 0 ∧ S.laplacian (F₀ + V) = 0 ∧
        S.hDiracDaggerTilde (F₀ + V) = 0) ∧
      (S.hDirac (S.hDiracTilde (F₀ + V) + S.wittDagger (Fin.last n) g₁) = 0 ∧
        S.hDiracDagger (S.hDiracTilde (F₀ + V) + S.wittDagger (Fin.last n) g₁) = 0) ∧
      S.hDiracTilde (F₀ + V) + S.wittDagger (Fin.last n) g₁ = S.hDirac (F₀ + V) :=
  S.potential_second_kind h₁ hF hV h34 hFd hFz hVd hVz hVe

end Pairs

/-! ## §4: complex differential forms (pp. 9–14) -/

section Forms

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (T : FormCalculus R (n + n))

/-- **[BDeSLS13, Property 1], p. 10**, the Kähler identities: for the complex forms on `ℂⁿ`
(`∂ = ∑ ∂_{zᵢ} dzᵢ ∧`, `∂̄ = ∑ ∂_{z̄ᵢ} dz̄ᵢ ∧`, `∂* = ∑ ∂_{z̄ᵢ}(−2∂_{zᵢ}⌋)`,
`∂̄* = ∑ ∂_{zᵢ}(−2∂_{z̄ᵢ}⌋)`), (i) `∂² = ∂̄² = ∂*² = ∂̄*² = 0`, (ii) `∂∂̄* + ∂̄*∂ = 0 = ∂*∂̄ + ∂̄∂*`,
(iii) `∂∂̄ + ∂̄∂ = 0 = ∂*∂̄* + ∂̄*∂*`, (iv) `∂∂* + ∂*∂ = −½Δ = ∂̄∂̄* + ∂̄*∂̄`. -/
theorem property_1 :
    (T.del * T.del = 0 ∧ T.delBar * T.delBar = 0 ∧ T.delStar * T.delStar = 0 ∧
        T.delBarStar * T.delBarStar = 0) ∧
      (T.del * T.delBarStar + T.delBarStar * T.del = 0 ∧
        T.delStar * T.delBar + T.delBar * T.delStar = 0) ∧
      (T.del * T.delBar + T.delBar * T.del = 0 ∧
        T.delStar * T.delBarStar + T.delBarStar * T.delStar = 0) ∧
      (T.del * T.delStar + T.delStar * T.del = (-(1 / 2) : ℂ) • T.laplacian ∧
        T.delBar * T.delBarStar + T.delBarStar * T.delBar = (-(1 / 2) : ℂ) • T.laplacian) :=
  ⟨⟨T.del_mul_del, T.delBar_mul_delBar, T.delStar_mul_delStar, T.delBarStar_mul_delBarStar⟩,
    ⟨T.del_mul_delBarStar_add, T.delStar_mul_delBar_add⟩, ⟨T.del_mul_delBar_add,
      T.delStar_mul_delBarStar_add⟩, T.del_mul_delStar_add, T.delBar_mul_delBarStar_add⟩

/-- **[BDeSLS13, p. 14]**: `∂̄ + ∂ = d` and `∂* + ∂̄* = d*`. -/
theorem section_4_d : T.delBar + T.del = T.d ∧ T.delStar + T.delBarStar = T.dStar :=
  ⟨by rw [add_comm, T.del_add_delBar], T.delStar_add_delBarStar⟩

end Forms

section Dictionary

open TensorProduct

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {n : ℕ}
  (S : WeylSystem (Module.End ℂ N) (n + n))

/-- **[BDeSLS13, p. 12]**: the identification of `F = φ 𝔣_{i₁}† ⋯ 𝔣_{iᵣ}† I`, `𝕊ₙ^{(r)}`-valued,
with the `(r, 0)`-form `F̃ = φ (−½dz_{i₁}) ∧ ⋯ ∧ (−½dz_{iᵣ})`, in the Fock realization of `𝕊ₙ`
(`𝔣ⱼ† = wⱼ ∧`, `I = 1`); `F = 0` iff `F̃ = 0`. -/
theorem section_4_identification (φ : N) (l : List (Fin n)) :
    formsOfSpinors N n (φ ⊗ₜ (l.map fun i => ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))).prod) =
        φ ⊗ₜ (l.map fun i => (-(1 / 2) : ℂ) • ExteriorAlgebra.ι ℂ (FormCalculus.dzCoeff i)).prod ∧
      Function.Injective (formsOfSpinors N n) :=
  ⟨formsOfSpinors_tmul_prod φ l, formsOfSpinors_injective⟩

/-- **[BDeSLS13, p. 14]**, corrected (`section_4_dictionary_printed`): `(∂_z F)~ = −½ ∂F̃` and
`(∂_z† F)~ = ∂*F̃`. -/
theorem section_4_dictionary (F : ExtForms N n) :
    formsOfSpinors N n ((fockDiracWeyl S).hDirac F) =
        (-(1 / 2) : ℂ) • (extFormCalculus S).del (formsOfSpinors N n F) ∧
      formsOfSpinors N n ((fockDiracWeyl S).hDiracDagger F) =
        (extFormCalculus S).delStar (formsOfSpinors N n F) :=
  ⟨formsOfSpinors_hDirac S F, formsOfSpinors_hDiracDagger S F⟩

/-- **[BDeSLS13, p. 14]**, as printed: `(∂_z F)~ = (−2)∂F̃`. It holds exactly when `∂_z F = 0`, the
correct factor being `−½`: the lines before it give `∂F̃ = (−2)(∂_z F)~`. -/
theorem section_4_dictionary_printed (F : ExtForms N n) :
    formsOfSpinors N n ((fockDiracWeyl S).hDirac F) =
        (-2 : ℂ) • (extFormCalculus S).del (formsOfSpinors N n F) ↔
      (fockDiracWeyl S).hDirac F = 0 :=
  formsOfSpinors_hDirac_printed_iff S F

end Dictionary

/-! ## §4: the Poincaré lemmata of `∂̄`, `∂`, `∂̄*`, `∂*` (pp. 10–11) -/

section Poincare

open TopologicalSpace SeveralComplex

/-- **[BDeSLS13, Theorem 5], p. 10** ("well known"), `Ω` an open polydisc or `ℂⁿ`: a smooth
`∂̄`-closed `(p, q + 1)`-form `φ` is `∂̄ψ` for a smooth `(p, q)`-form `ψ`. -/
theorem theorem_5_p10 {n : ℕ} {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U) {p q : ℕ}
    {φ : BiForm U} (hφ : IsBideg p (q + 1) φ) (hcl : biDbar U φ = 0) :
    ∃ ψ, IsBideg p q ψ ∧ biDbar U ψ = φ :=
  exists_biDbar_eq hU.dbarSolvable hφ hcl

/-- **[BDeSLS13, Theorem 4'], p. 10**, `Ω` an open polydisc or `ℂⁿ`: a smooth `∂`-closed
`(p + 1, q)`-form `φ` is `∂ψ` for a smooth `(p, q)`-form `ψ`. -/
theorem theorem_4_prime {n : ℕ} {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U) {p q : ℕ}
    {φ : BiForm U} (hφ : IsBideg (p + 1) q φ) (hcl : biDel U φ = 0) :
    ∃ ψ, IsBideg p q ψ ∧ biDel U ψ = φ :=
  exists_biDel_eq hU.dbarSolvable hφ hcl

/-- **[BDeSLS13, Theorem 5], p. 11**, `Ω` an open polydisc or `ℂⁿ`: a smooth `∂̄`-closed
`(p, q + 1)`-form `φ` is `∂̄ψ` for a smooth `(p, q)`-form `ψ` with `∂̄*ψ = 0`. -/
theorem theorem_5_p11 {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U)
    {p q : ℕ} {φ : BiForm U} (hφ : IsBideg p (q + 1) φ) (hcl : biDbar U φ = 0) :
    ∃ ψ, IsBideg p q ψ ∧ biDbar U ψ = φ ∧ biDbarStar U ψ = 0 :=
  exists_biDbar_eq_biDbarStar_eq_zero hU.dbarSolvable (lapSurj hn U) hφ hcl

/-- **[BDeSLS13, Theorem 5'], p. 11**, `Ω` an open polydisc or `ℂⁿ`: a smooth `∂`-closed
`(p + 1, q)`-form `φ` is `∂ψ` for a smooth `(p, q)`-form `ψ` with `∂*ψ = 0`. -/
theorem theorem_5_prime {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U)
    {p q : ℕ} {φ : BiForm U} (hφ : IsBideg (p + 1) q φ) (hcl : biDel U φ = 0) :
    ∃ ψ, IsBideg p q ψ ∧ biDel U ψ = φ ∧ biDelStar U ψ = 0 :=
  exists_biDel_eq_biDelStar_eq_zero hU.dbarSolvable (lapSurj hn U) hφ hcl

/-- **[BDeSLS13, Theorem 6], p. 11**, `Ω` an open polydisc or `ℂⁿ`, the paper's `q − 1` read as
`q`, `q < n`: a smooth `∂̄*`-closed `(p, q)`-form `φ` is `∂̄*ψ` for a smooth `(p, q + 1)`-form
`ψ` with `∂̄ψ = 0`. -/
theorem theorem_6 {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U)
    {p q : ℕ} (hq : q + 1 ≤ n) {φ : BiForm U} (hφ : IsBideg p q φ) (hcl : biDbarStar U φ = 0) :
    ∃ ψ, IsBideg p (q + 1) ψ ∧ biDbarStar U ψ = φ ∧ biDbar U ψ = 0 :=
  exists_biDbarStar_eq_biDbar_eq_zero hU.dbarSolvable (lapSurj hn U) hq hφ hcl

/-- **[BDeSLS13, Theorem 6'], p. 11**, `Ω` an open polydisc or `ℂⁿ`, the paper's `p − 1` read as
`p`, `p < n`: a smooth `∂*`-closed `(p, q)`-form `φ` is `∂*ψ` for a smooth `(p + 1, q)`-form `ψ`
with `∂ψ = 0`. -/
theorem theorem_6_prime {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U)
    {p q : ℕ} (hp : p + 1 ≤ n) {φ : BiForm U} (hφ : IsBideg p q φ) (hcl : biDelStar U φ = 0) :
    ∃ ψ, IsBideg (p + 1) q ψ ∧ biDelStar U ψ = φ ∧ biDel U ψ = 0 :=
  exists_biDelStar_eq_biDel_eq_zero hU.dbarSolvable (lapSurj hn U) hp hφ hcl

/-- **[BDeSLS13, Theorem 7], p. 14**, `Ω` an open polydisc or `ℂⁿ`: a smooth `𝕊ₙ^{(r+1)}`-valued
`F` with `∂_z F = 0` is `∂_z G` for a smooth `𝕊ₙ^{(r)}`-valued `G` with `∂_z† G = 0`. -/
theorem theorem_7 {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U) {r : ℕ}
    {F : ExtForms (SmoothOn U) n}
    (hF : (smoothFockDW U).spinEuler F = ((r + 1 : ℕ) : ℂ) • F)
    (hD : (smoothFockDW U).hDirac F = 0) :
    ∃ G, (smoothFockDW U).spinEuler G = (r : ℂ) • G ∧ (smoothFockDW U).hDirac G = F ∧
      (smoothFockDW U).hDiracDagger G = 0 :=
  exists_hDirac_eq_hDiracDagger_eq_zero hU.dbarSolvable (lapSurj hn U) hF hD

/-- **[BDeSLS13, Theorem 7'], p. 14**, `Ω` an open polydisc or `ℂⁿ`, `r < n`: a smooth
`𝕊ₙ^{(r)}`-valued `F` with `∂_z† F = 0` is `∂_z† G` for a smooth `𝕊ₙ^{(r+1)}`-valued `G` with
`∂_z G = 0`. -/
theorem theorem_7_prime {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U)
    {r : ℕ} (hr : r + 1 ≤ n) {F : ExtForms (SmoothOn U) n}
    (hF : (smoothFockDW U).spinEuler F = (r : ℂ) • F)
    (hD : (smoothFockDW U).hDiracDagger F = 0) :
    ∃ G, (smoothFockDW U).spinEuler G = ((r + 1 : ℕ) : ℂ) • G ∧
      (smoothFockDW U).hDiracDagger G = F ∧ (smoothFockDW U).hDirac G = 0 :=
  exists_hDiracDagger_eq_hDirac_eq_zero hU.dbarSolvable (lapSurj hn U) hr hF hD

/-- **[BDeSLS13, Corollary 1 (i)–(iv)], p. 14**, `Ω` an open polydisc or `ℂⁿ`: for a smooth
`𝕊ₙ^{(r+1)}`-valued `F₀` with `∂_z F₀ = 0`, `r < n`, a sequence of smooth functions with
(i) `∂_z F₂ₖ₊₁ = F₂ₖ`, (ii) `∂_z† F₂ₖ₊₁ = 0`, (iii) `∂_z F₂ₖ₊₂ = 0`, (iv) `∂_z† F₂ₖ₊₂ = F₂ₖ₊₁`, the
odd terms `𝕊ₙ^{(r)}`-valued, the even ones `𝕊ₙ^{(r+1)}`-valued; (v)–(vi) are `corollary_1`. -/
theorem corollary_1_existence {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)}
    (hU : PolydiscOrUniv U) {r : ℕ} (hr : r + 1 ≤ n) {F₀ : ExtForms (SmoothOn U) n}
    (hF₀ : (smoothFockDW U).spinEuler F₀ = ((r + 1 : ℕ) : ℂ) • F₀)
    (hD : (smoothFockDW U).hDirac F₀ = 0) :
    ∃ F : ℕ → ExtForms (SmoothOn U) n, F 0 = F₀ ∧ ∀ k,
      ((smoothFockDW U).spinEuler (F (2 * k + 1)) = (r : ℂ) • F (2 * k + 1) ∧
        (smoothFockDW U).hDirac (F (2 * k + 1)) = F (2 * k) ∧
        (smoothFockDW U).hDiracDagger (F (2 * k + 1)) = 0) ∧
      ((smoothFockDW U).spinEuler (F (2 * k + 2)) = ((r + 1 : ℕ) : ℂ) • F (2 * k + 2) ∧
        (smoothFockDW U).hDirac (F (2 * k + 2)) = 0 ∧
        (smoothFockDW U).hDiracDagger (F (2 * k + 2)) = F (2 * k + 1)) :=
  exists_hDirac_chain hU.dbarSolvable (lapSurj hn U) hr hF₀ hD

/-- **[BDeSLS13, Corollary 2 (i)–(iv)], p. 15**, `Ω` an open polydisc or `ℂⁿ`: for a smooth
`𝕊ₙ^{(r)}`-valued `G₀` with `∂_z† G₀ = 0`, `r < n`, a sequence of smooth functions with
(i) `∂_z† G₂ₖ₊₁ = G₂ₖ`, (ii) `∂_z G₂ₖ₊₁ = 0`, (iii) `∂_z† G₂ₖ₊₂ = 0`, (iv) `∂_z G₂ₖ₊₂ = G₂ₖ₊₁`,
the odd terms `𝕊ₙ^{(r+1)}`-valued, the even ones `𝕊ₙ^{(r)}`-valued; (v)–(vi) are
`corollary_2`. -/
theorem corollary_2_existence {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)}
    (hU : PolydiscOrUniv U) {r : ℕ} (hr : r + 1 ≤ n) {G₀ : ExtForms (SmoothOn U) n}
    (hG₀ : (smoothFockDW U).spinEuler G₀ = (r : ℂ) • G₀)
    (hD : (smoothFockDW U).hDiracDagger G₀ = 0) :
    ∃ G : ℕ → ExtForms (SmoothOn U) n, G 0 = G₀ ∧ ∀ k,
      ((smoothFockDW U).spinEuler (G (2 * k + 1)) = ((r + 1 : ℕ) : ℂ) • G (2 * k + 1) ∧
        (smoothFockDW U).hDiracDagger (G (2 * k + 1)) = G (2 * k) ∧
        (smoothFockDW U).hDirac (G (2 * k + 1)) = 0) ∧
      ((smoothFockDW U).spinEuler (G (2 * k + 2)) = (r : ℂ) • G (2 * k + 2) ∧
        (smoothFockDW U).hDiracDagger (G (2 * k + 2)) = 0 ∧
        (smoothFockDW U).hDirac (G (2 * k + 2)) = G (2 * k + 1)) :=
  exists_hDiracDagger_chain hU.dbarSolvable (lapSurj hn U) hr hG₀ hD

/-- **[BDeSLS13, Corollary 3], p. 15**, `Ω` an open polydisc or `ℂⁿ`: for `M₀` smooth,
`𝕊ₙ^{(r+1)}`-valued, `r + 2 ≤ n`, and Hermitean monogenic, and every `k ≥ 1`, a smooth `H` with
`(∂_z∂_z†)^k H = M₀`, `(∂_z†∂_z)^k H = −M₀` and `(∂_z∂_z† + ∂_z†∂_z)^k H = 0`, i.e. `Δ^k H = 0`. -/
theorem corollary_3_existence {n : ℕ} (hn : 1 ≤ n) {U : Opens (Fin n → ℂ)}
    (hU : PolydiscOrUniv U) {r : ℕ} (hr : r + 2 ≤ n) {M₀ : ExtForms (SmoothOn U) n}
    (hM₀ : (smoothFockDW U).spinEuler M₀ = ((r + 1 : ℕ) : ℂ) • M₀)
    (hD : (smoothFockDW U).hDirac M₀ = 0) (hD' : (smoothFockDW U).hDiracDagger M₀ = 0) {k : ℕ}
    (hk : 1 ≤ k) : ∃ H : ExtForms (SmoothOn U) n,
      (((smoothFockDW U).hDirac * (smoothFockDW U).hDiracDagger) ^ k) H = M₀ ∧
      (((smoothFockDW U).hDiracDagger * (smoothFockDW U).hDirac) ^ k) H = -M₀ ∧
      (((smoothFockDW U).hDirac * (smoothFockDW U).hDiracDagger +
        (smoothFockDW U).hDiracDagger * (smoothFockDW U).hDirac) ^ k) H = 0 :=
  exists_polyharmonic_primitive hU.dbarSolvable (lapSurj hn U) hr hM₀ hD hD' hk

/-- **[BDeSLS13, Theorem 3], p. 8**, existence, on a polydisc, `g⁰` `𝕊^{(r)}`-valued with `r ≥ 1`
(`theorem_3_existence_printed`): for `g⁰` smooth on `D = ∏ⱼ B(cⱼ, Rⱼ) ⊆ ℂ^{n+1}` with values in
`⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`, harmonic and in `Ker ∂̃_z`, there is on `Ω₀ = ∏ⱼ B(cⱼ, R'ⱼ)`,
`0 < R'ⱼ < Rⱼ`, a harmonic `g¹` with the same value space, in `Ker ∂̃_z†`, with `(g⁰, g¹)` a
Hermitean conjugate pair. -/
theorem theorem_3_existence {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {r : ℕ} (hr : 1 ≤ r)
    {g₀ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)}
    (hdeg : (smoothFockDW _).spinEuler g₀ = (r : ℂ) • g₀)
    (h₀ : (smoothFockDW _).witt (Fin.last n) g₀ = 0)
    (h31 : (smoothFockDW _).hDiracTilde g₀ = 0) (hΔ : (smoothFockDW _).laplacian g₀ = 0) :
    ∃ g₁ : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
      (smoothFockDW _).witt (Fin.last n) g₁ = 0 ∧ (smoothFockDW _).hDiracDaggerTilde g₁ = 0 ∧
      (smoothFockDW _).laplacian g₁ = 0 ∧
      ((smoothFockDW _).hDirac (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) g₁) = 0 ∧
        (smoothFockDW _).hDiracDagger (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) g₁) = 0) :=
  exists_conjugatePair_polydisc hn hR' hRR hr hdeg h₀ h31 hΔ

/-- **[BDeSLS13, Theorem 9], p. 18**, existence, on a polydisc, `g⁰` `𝕊^{(r)}`-valued with
`r ≥ 1` (`theorem_9_existence_printed`): for `g⁰` as in Theorem 3 there is on `Ω₀` a potential of
the first kind `H¹` with values in `⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`: (i) harmonic and in `Ker ∂̃_z`, (ii)
`g¹ = ∂̃_z† H¹` conjugate to `g⁰`, (iii) `g⁰ + 𝔣ₙ†g¹ = −∂_z†(𝔣ₙ†H¹)` `h`-monogenic. -/
theorem theorem_9_existence {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {r : ℕ} (hr : 1 ≤ r)
    {g₀ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)}
    (hdeg : (smoothFockDW _).spinEuler g₀ = (r : ℂ) • g₀)
    (h₀ : (smoothFockDW _).witt (Fin.last n) g₀ = 0)
    (h31 : (smoothFockDW _).hDiracTilde g₀ = 0) (hΔ : (smoothFockDW _).laplacian g₀ = 0) :
    ∃ H : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
      (smoothFockDW _).witt (Fin.last n) H = 0 ∧
      ((smoothFockDW _).laplacian H = 0 ∧ (smoothFockDW _).hDiracTilde H = 0) ∧
      ((smoothFockDW _).hDirac (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) ((smoothFockDW _).hDiracDaggerTilde H)) = 0 ∧
        (smoothFockDW _).hDiracDagger (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) ((smoothFockDW _).hDiracDaggerTilde H)) = 0) ∧
      fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) ((smoothFockDW _).hDiracDaggerTilde H) =
        -(smoothFockDW _).hDiracDagger ((smoothFockDW _).wittDagger (Fin.last n) H) :=
  exists_potential_first_kind_polydisc hn hR' hRR hr hdeg h₀ h31 hΔ

/-- **[BDeSLS13, Theorem 9'], p. 19**, existence, on a polydisc, `g¹` `𝕊^{(r)}`-valued with
`r < n` (`theorem_9_prime_existence_printed`): for `g¹` smooth on `D` with values in
`⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`, harmonic and in `Ker ∂̃_z†`, there is on `Ω₀` a potential of the second
kind `H⁰` with the same value space: (i) harmonic and in `Ker ∂̃_z†`, (ii) `g⁰ = ∂̃_z H⁰`
conjugate to `g¹`, (iii) `g⁰ + 𝔣ₙ†g¹ = ∂_z H⁰` `h`-monogenic. -/
theorem theorem_9_prime_existence {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {r : ℕ}
    (hr : r + 1 ≤ n) {g₁ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)}
    (hdeg : (smoothFockDW _).spinEuler g₁ = (r : ℂ) • g₁)
    (h₁ : (smoothFockDW _).witt (Fin.last n) g₁ = 0)
    (h34 : (smoothFockDW _).hDiracDaggerTilde g₁ = 0) (hΔ : (smoothFockDW _).laplacian g₁ = 0) :
    ∃ H : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
      ((smoothFockDW _).witt (Fin.last n) H = 0 ∧ (smoothFockDW _).laplacian H = 0 ∧
        (smoothFockDW _).hDiracDaggerTilde H = 0) ∧
      ((smoothFockDW _).hDirac ((smoothFockDW _).hDiracTilde H + (smoothFockDW _).wittDagger
          (Fin.last n) (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₁)) = 0 ∧
        (smoothFockDW _).hDiracDagger ((smoothFockDW _).hDiracTilde H +
          (smoothFockDW _).wittDagger (Fin.last n)
            (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₁)) = 0) ∧
      (smoothFockDW _).hDiracTilde H + (smoothFockDW _).wittDagger (Fin.last n)
          (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₁) =
        (smoothFockDW _).hDirac H :=
  exists_potential_second_kind_polydisc hn hR' hRR hr hdeg h₁ h34 hΔ

end Poincare

/-! ## §4: chains of primitives (pp. 14–16) -/

section Chains

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + n))

/-- **[BDeSLS13, Corollary 1 (v)–(vi)], p. 14**: for a sequence with (i) `∂_z F₂ₖ₋₁ = F₂ₖ₋₂` and
(iv) `∂_z† F₂ₖ = F₂ₖ₋₁`, `k ≥ 1`, (v) `(∂_z∂_z†)^k F₂ₖ = F₀` and (vi)
`∂_z(∂_z†∂_z)^{k−1} F₂ₖ₋₁ = F₀`. -/
theorem corollary_1 (F : ℕ → M) (h1 : ∀ k, S.hDirac (F (2 * k + 1)) = F (2 * k))
    (h4 : ∀ k, S.hDiracDagger (F (2 * k + 2)) = F (2 * k + 1)) :
    (∀ k, ((S.hDirac * S.hDiracDagger) ^ k) (F (2 * k)) = F 0) ∧
      ∀ k, S.hDirac (((S.hDiracDagger * S.hDirac) ^ k) (F (2 * k + 1))) = F 0 :=
  chain_primitives _ _ F h1 h4

/-- **[BDeSLS13, Corollary 2 (v)–(vi)], p. 15**: for a sequence with (i) `∂_z† G₂ₖ₋₁ = G₂ₖ₋₂` and
(iv) `∂_z G₂ₖ = G₂ₖ₋₁`, (v) `(∂_z†∂_z)^k G₂ₖ = G₀` and (vi) `∂_z†(∂_z∂_z†)^{k−1} G₂ₖ₋₁ = G₀`. -/
theorem corollary_2 (G : ℕ → M) (h1 : ∀ k, S.hDiracDagger (G (2 * k + 1)) = G (2 * k))
    (h4 : ∀ k, S.hDirac (G (2 * k + 2)) = G (2 * k + 1)) :
    (∀ k, ((S.hDiracDagger * S.hDirac) ^ k) (G (2 * k)) = G 0) ∧
      ∀ k, S.hDiracDagger (((S.hDirac * S.hDiracDagger) ^ k) (G (2 * k + 1))) = G 0 :=
  chain_primitives _ _ G h1 h4

/-- **[BDeSLS13, Corollary 3], p. 15**: from `F₂ₖ` of Corollary 1 (`(∂_z∂_z†)^k F₂ₖ = M₀`,
`∂_z F₂ₖ = 0`) and `G₂ₖ` of Corollary 2 (`(∂_z†∂_z)^k G₂ₖ = M₀`, `∂_z† G₂ₖ = 0`), `k ≥ 1`,
`H = F₂ₖ − G₂ₖ` has (i) `(∂_z∂_z†)^k H = M₀`, (ii) `(∂_z†∂_z)^k H = −M₀`, (iii)
`(∂_z∂_z† + ∂_z†∂_z)^k H = 0`, so `Δ^k H = 0`. -/
theorem corollary_3 {k : ℕ} (hk : 1 ≤ k) {F G M₀ : M}
    (hF : ((S.hDirac * S.hDiracDagger) ^ k) F = M₀) (hF0 : S.hDirac F = 0)
    (hG : ((S.hDiracDagger * S.hDirac) ^ k) G = M₀) (hG0 : S.hDiracDagger G = 0) :
    ((S.hDirac * S.hDiracDagger) ^ k) (F - G) = M₀ ∧
      ((S.hDiracDagger * S.hDirac) ^ k) (F - G) = -M₀ ∧
      ((S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ^ k) (F - G) = 0 :=
  corollary_3_of_chains S.hDirac_mul_hDirac S.hDiracDagger_mul_hDiracDagger hk hF hF0 hG hG0

end Chains

/-! ## §5: the polynomial Poincaré lemmata (pp. 16–17) -/

section Polynomial

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
  (𝔊 : CliffordGens A (n + n)) {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y))
include hG

/-- **[BDeSLS13, Theorem 8], p. 16**: for `1 ≤ r` and `P ∈ P^{(r)}_{a,b}` with `∂_z P = 0` there is
`Q ∈ P^{(r−1)}_{a+1,b}` with (i) `∂_z Q = P` and (ii) `∂_z† Q = 0`. -/
theorem theorem_8 (a b r : ℕ) (hr : 1 ≤ r) {P : HPoly A n} (hP : P ∈ hPolySpin 𝔊 a b (n - r))
    (hDP : (hPolyDW 𝔊).hDirac P = 0) :
    ∃ Q ∈ hPolySpin 𝔊 (a + 1) b (n - r + 1),
      (hPolyDW 𝔊).hDirac Q = P ∧ (hPolyDW 𝔊).hDiracDagger Q = 0 :=
  exists_hDirac_primitive 𝔊 bA hG a b r hr hP hDP

/-- **[BDeSLS13, Theorem 8'], p. 17**: for `r + 1 ≤ n` and `P ∈ P^{(r)}_{a,b}` with `∂_z† P = 0`
there is `Q ∈ P^{(r+1)}_{a,b+1}` with (i) `∂_z† Q = P` and (ii) `∂_z Q = 0`. -/
theorem theorem_8_prime (a b r : ℕ) (hrn : r + 1 ≤ n) {P : HPoly A n}
    (hP : P ∈ hPolySpin 𝔊 a b (n - r)) (hDP : (hPolyDW 𝔊).hDiracDagger P = 0) :
    ∃ Q ∈ hPolySpin 𝔊 a (b + 1) (n - r - 1),
      (hPolyDW 𝔊).hDiracDagger Q = P ∧ (hPolyDW 𝔊).hDirac Q = 0 :=
  exists_hDiracDagger_primitive 𝔊 bA hG a b r hrn hP hDP

omit [FiniteDimensional ℂ A] hG in
/-- **[BDeSLS13, Theorems 8 and 8'], pp. 16–17**: `Q` is determined up to a Hermitean monogenic
polynomial of its space. -/
theorem theorem_8_unique {a b v : ℤ} {P Q Q' : HPoly A n} (hQ : Q ∈ hPolySpin 𝔊 a b v)
    (hQ' : Q' ∈ hPolySpin 𝔊 a b v) :
    ((hPolyDW 𝔊).hDirac Q = P ∧ (hPolyDW 𝔊).hDiracDagger Q = 0 →
        (hPolyDW 𝔊).hDirac Q' = P ∧ (hPolyDW 𝔊).hDiracDagger Q' = 0 → Q - Q' ∈ hMonSpin 𝔊 a b v) ∧
      ((hPolyDW 𝔊).hDiracDagger Q = P ∧ (hPolyDW 𝔊).hDirac Q = 0 →
        (hPolyDW 𝔊).hDiracDagger Q' = P ∧ (hPolyDW 𝔊).hDirac Q' = 0 →
          Q - Q' ∈ hMonSpin 𝔊 a b v) :=
  ⟨fun h1 h2 => hDirac_primitive_sub_mem 𝔊 hQ hQ' h1 h2,
    fun h1 h2 => hDiracDagger_primitive_sub_mem 𝔊 hQ hQ' h1 h2⟩

end Polynomial

/-! ## Errata: the printed forms that fail -/

/-- **[BDeSLS13, Theorem 4], p. 9**, as printed: for every solution `G⁰` of `∂_{zₙ}G⁰ = ∂̃_z g¹`
and `h⁰` as stated, `∂̃_z(G⁰ + h⁰) = 0`. It fails for smooth functions on `ℂⁿ`, `n ≥ 2`:
`g¹ = 0`, `G⁰ = z₁I`, `h⁰ = 0` give `∂̃_z g⁰ = 𝔣₁†I ≠ 0`. -/
theorem theorem_4_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ g₁ G₀ h₀ : cliffordSmoothFun (n + 1 + (n + 1)),
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) g₁ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) G₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) h₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde g₁ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde
          ((smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde g₁) +
        (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n)
          ((smoothDiracWeylC (n + 1 + (n + 1))).dzc (Fin.last n) g₁) = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n) G₀ =
        (smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde g₁ →
      (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n) h₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde h₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde h₀ =
        -(smoothDiracWeylC (n + 1 + (n + 1))).dzc (Fin.last n) g₁ -
          (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde G₀ →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde (G₀ + h₀) = 0 :=
  smoothDiracWeylC_not_conjugatePair_of_system'_printed hn

/-- **[BDeSLS13, Theorem 9'], p. 19**, as printed: with `V(z̄ₙ, z̃, z̃†) ∈ Ker ∂̃_z†` solving
`∂̃_z†∂̃_z V = ∂_{z̄ₙ} g¹ − ∂̃_z†∂̃_z F⁰`, `∂_z H⁰` is `h`-monogenic. It fails for smooth functions on
`ℂⁿ`, `n ≥ 2`: `g¹ = z̄ₙI`, `F⁰ = zₙz̄ₙI`, `V = z₁z̄₁I`. -/
theorem theorem_9_prime_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ g₁ F₀ V : cliffordSmoothFun (n + 1 + (n + 1)),
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) g₁ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde g₁ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde
          ((smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde g₁) +
        (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n)
          ((smoothDiracWeylC (n + 1 + (n + 1))).dzc (Fin.last n) g₁) = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) F₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde F₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n) F₀ = g₁ →
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) V = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde V = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n) V = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde
          ((smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde V) =
        (smoothDiracWeylC (n + 1 + (n + 1))).dzc (Fin.last n) g₁ -
          (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde
            ((smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde F₀) →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDagger
        ((smoothDiracWeylC (n + 1 + (n + 1))).hDirac (F₀ + V)) = 0 :=
  smoothDiracWeylC_not_potential_second_kind_printed hn

section PrintedExistence

open TopologicalSpace SeveralComplex

/-- **[BDeSLS13, Theorem 3], p. 8**, as printed, existence for every `g⁰` with values in
`⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`, harmonic and in `Ker ∂̃_z`: it fails for `g⁰ = zₙI` (on the polydisc of
radii `2`, `Ω₀` that of radii `1`), since `∂̃_z g¹` has no scalar part while `∂_{zₙ} g⁰ = I`; the
degree condition of `theorem_3_existence` excludes it. -/
theorem theorem_3_existence_printed {n : ℕ} :
    ¬ ∀ (c : Fin (n + 1) → ℂ) (R R' : Fin (n + 1) → ℝ), (∀ i, 0 < R' i) →
      ∀ (hRR : ∀ i, R' i < R i) (g₀ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)),
      (smoothFockDW _).witt (Fin.last n) g₀ = 0 → (smoothFockDW _).hDiracTilde g₀ = 0 →
      (smoothFockDW _).laplacian g₀ = 0 →
      ∃ g₁ : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
        (smoothFockDW _).witt (Fin.last n) g₁ = 0 ∧
        (smoothFockDW _).hDirac (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) g₁) = 0 :=
  not_forall_exists_conjugatePair_polydisc

/-- **[BDeSLS13, Theorem 9], p. 18**, as printed, existence for every `g⁰` as in Theorem 3: it
fails for `g⁰ = zₙI`, which has no conjugate `g¹ = ∂̃_z† H¹`. -/
theorem theorem_9_existence_printed {n : ℕ} :
    ¬ ∀ (c : Fin (n + 1) → ℂ) (R R' : Fin (n + 1) → ℝ), (∀ i, 0 < R' i) →
      ∀ (hRR : ∀ i, R' i < R i) (g₀ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)),
      (smoothFockDW _).witt (Fin.last n) g₀ = 0 → (smoothFockDW _).hDiracTilde g₀ = 0 →
      (smoothFockDW _).laplacian g₀ = 0 →
      ∃ H : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
        (smoothFockDW _).witt (Fin.last n) H = 0 ∧
        (smoothFockDW _).hDirac (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) ((smoothFockDW _).hDiracDaggerTilde H)) = 0 :=
  not_forall_exists_potential_first_kind_polydisc

/-- **[BDeSLS13, Theorem 9'], p. 19**, as printed, existence for every `g¹` with values in
`⋀†(𝔣₁†, …, 𝔣ₙ₋₁†) I`, harmonic and in `Ker ∂̃_z†`: it fails for
`g¹ = z̄ₙ𝔣₁† ⋯ 𝔣ₙ₋₁†I`, since `∂̃_z†(∂̃_z H⁰)` has no component of top degree while
`∂_{z̄ₙ} g¹ = 𝔣₁† ⋯ 𝔣ₙ₋₁†I`; the degree condition of `theorem_9_prime_existence` excludes it. -/
theorem theorem_9_prime_existence_printed {n : ℕ} :
    ¬ ∀ (c : Fin (n + 1) → ℂ) (R R' : Fin (n + 1) → ℝ), (∀ i, 0 < R' i) →
      ∀ (hRR : ∀ i, R' i < R i) (g₁ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)),
      (smoothFockDW _).witt (Fin.last n) g₁ = 0 → (smoothFockDW _).hDiracDaggerTilde g₁ = 0 →
      (smoothFockDW _).laplacian g₁ = 0 →
      ∃ H : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
        (smoothFockDW _).witt (Fin.last n) H = 0 ∧
        (smoothFockDW _).hDiracDagger ((smoothFockDW _).hDiracTilde H +
          (smoothFockDW _).wittDagger (Fin.last n)
            (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₁)) = 0 :=
  not_forall_exists_potential_second_kind_polydisc

end PrintedExistence

/-- **[BDeSLS13, Lemma 1], p. 2**, as printed, with the kernel `1/(w − z̄)`: `F̃(z) = T[f](z̄)`, so
`∂_z F̃(z) = f(z̄)`; for `f(w) = w`, `Ω = ℂ`, `Ω₀` the unit square and `z = i/2`, `∂_z F̃ = −i/2`. -/
theorem lemma_1_printed :
    ¬ ∀ (Ω Ω₀ : Set (EuclideanPoint 2)) (f : ℂ → ℂ), IsOpen Ω → IsOpen Ω₀ →
      IsCompact (closure Ω₀) → closure Ω₀ ⊆ Ω →
      (∀ p ∈ Ω, DifferentiableAt ℂ f (p 0 + p 1 * Complex.I)) →
      ∀ p ∈ Ω₀,
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * Complex.I) / ((q 0 + q 1 * Complex.I) -
              starRingEnd ℂ (p 0 + p 1 * Complex.I)))) p (Pi.single 0 1) -
          Complex.I * fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * Complex.I) / ((q 0 + q 1 * Complex.I) -
              starRingEnd ℂ (p 0 + p 1 * Complex.I)))) p (Pi.single 1 1)) =
          f (p 0 + p 1 * Complex.I) :=
  not_forall_conjugatePompeiu_printed

/-- **[BDeSLS13, Lemma 2], p. 3**, as printed, with the kernel `E(Y − X) = −E(X − Y)`: `D̄F̃ = −f`;
for `f = 1` on `ℝ^{m+1}` and `Ω₀` the unit ball, `D̄F̃(0) = −1`. -/
theorem lemma_2_printed {n : ℕ} (hn : 2 ≤ n + 1) :
    ¬ ∀ (Ω Ω₀ : Set (EuclideanPoint (n + 1))) (f : EuclideanPoint (n + 1) →
        EuclideanCliffordAlgebra (n + 1)), IsOpen Ω → IsOpen Ω₀ → IsCompact (closure Ω₀) →
        closure Ω₀ ⊆ Ω → SmoothMonogenicOnNhd f Ω →
        ∀ x ∈ Ω₀, -smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
          (standardBasisVector 0) * conjugateTeodorescuPrinted Ω₀ f y) x = f x :=
  not_forall_conjugateTeodorescu_printed hn

end CliffordAnalysis.BDeSLS13
