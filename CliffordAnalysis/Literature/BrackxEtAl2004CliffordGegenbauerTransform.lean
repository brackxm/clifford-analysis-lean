/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordGegenbauerCWT
public import CliffordAnalysis.Transform.HermiteWaveletLine
public import CliffordAnalysis.Spherical.Spin.PinSurjective
public import CliffordAnalysis.Spherical.SphereAngularSymmetry

/-!
# [BDeSS04b]: The Clifford–Gegenbauer polynomials and the associated continuous wavelet transform

F. Brackx, N. De Schepper and F. Sommen, "The Clifford–Gegenbauer polynomials and the associated
continuous wavelet transform," *Integral Transforms Spec. Funct.* **15** (2004), no. 5, 387–404
(doi:10.1080/10652460410001727536, Zbl 1062.30057).  Read in full in the authors' LaTeX source and its
30-page preprint PDF, whose page numbers the docstrings give (the journal's pages, 387–404, were not seen);
the formulas were checked against the rendered pages.  The corpus has a second file, "The Clifford–Gegenbauer
continuous wavelet transform" (22 pp.), an earlier version of the same paper: its §§3–4 are the same text, its
introduction cites only [BS00] and [BS01b], and no separate publication of it was found on zbMATH or
Crossref; it was compared with the version read and adds nothing.  §1, p. 2: introduction.  §2, pp. 3–7: the
continuous wavelet transform.  §3, pp. 7–12: Clifford analysis.  §4, pp. 12–18: the radial
Clifford–Gegenbauer polynomials, wavelets and CWT.  §5, pp. 18–28: the generalized ones.  The paper has three
numbered propositions and the displays (1)–(7).

The setting.  `ℝ_{0,m}` is `EuclideanCliffordAlgebra m`, the vector variable `x` is
`CliffordAlgebra.ι (euclideanQuadraticForm m) x`; `ℂ_m` is `CliffordCoordVec m` with the conjugation
`cliffordDagger` and the product `cliffordCoordMul`, `a ∈ ℝ_{0,m}` read in `ℂ_m` is `cliffordC m a` and an
`ℝ_{0,m}`-valued function `cliffordCFun F`; `(1 + |x|²)^α` is `gegenbauerWeight α`; a real polynomial `p` in the
vector variable acts on a Clifford polynomial by `vecPolyAct p`; `G_{ℓ,m,k,α}` is the real polynomial
`gegenbauerVector (m + 2k) α ℓ` evaluated at `x` (`cliffordGegenbauerVec m k α ℓ x`; `k = 0` for the radial
ones), the paper's `P_k ∈ M⁺_ℓ(k)` a Clifford polynomial `P` homogeneous of degree `k` (`homogeneousCliffordSubmodule`)
and monogenic (`PolynomialMonogenic`); `ψ_{t,m,k,α}` is `cliffordGegenbauerWavelet m P k t α`, the radial
`ψ_{t,m,α}` the case `P = 1`, `k = 0`; `∫ F dV` of an `ℝ_{0,m}`-valued `F` is `cliffordIntegral F`;
`𝓕f(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` is `cliffordHat`; `K_ν` is `macdonaldK ν`,
`K_ν(x) = ½ ∫₀^∞ t^{ν−1} e^{−(x/2)(t + 1/t)} dt`; `A_{m−1}` is `sphereArea m`; the CGCWT is `gegenbauerRadialCWT`,
the GCGCWT `gegenbauerCWT`, their constants `gegenbauerRadialAdmissibility`, `gegenbauerAdmissibility`, the inner
products `cliffordWaveletBracket` and `cliffordSpinWaveletBracket`.

Where the formal statement departs from the paper:

* "`G_{ℓ,m,k,α}` is a polynomial of degree `ℓ`" is read as degree at most `ℓ` with the top coefficient
  `∏_{i<ℓ} −(2(α − i) + B_i)` (it vanishes for some `α`, e.g. `G₁ = −2αx` at `α = 0`);
* the CK extensions of `(1 + |x|²)^α` and `(1 + |x|²)^α P_k` are monogenic on an `x₀`-normal neighbourhood of
  `ℝᵐ` and their series hold near each `(0, x)`, in coordinates;
* the derivation of the recurrence for `G_{2ℓ+2,m,k,α}` (p. 19) and the Stokes arguments of the proofs of
  Propositions 1 and 2 (pp. 13, 21–23) are read in their end points: the recurrences, and the vanishing of
  `∫ (1 + |x|²)^α P̄_{k₁} x^ℓ G_{t,m,k₂,α+t} P_{k₂}` by integration by parts along coordinate lines;
* the Fourier transform of `(1 + |x|²)^{α+t}` and its spherical and Bessel forms (p. 16) are stated where the
  weight is integrable, `2(α + t) + m < 0`; (5) and (7) hold for every `0 < t < (−2α − m + 1 − k)/2`, `u ≠ 0`, the
  proof transforming `∂((1 + |x|²)^{α+t} P_k)` instead;
* the Funk–Hecke and Bessel steps of the proof of Proposition 3 (p. 25) are not restated, its end points are
  (Hecke's step and the last display); the intermediate form of `ψ̂_{t,m,k,α}` with `P_k(i∂_u)` (p. 24) is
  read through Proposition 3 and (7), as in [BDeSS03];
* the integral forms of the CGCWT and GCGCWT with `Ḡ` and `P̄_k` (pp. 17, 27) are read as the pairing
  `⟨ψ^{a,b,s}, f⟩`, with `(ψ(x))‾ = (1 + |x|²)^α P̄_k(x) Ḡ_{t,m,k,α+t}(x)`;
* the Parseval formulas and the isometry are stated for Schwartz signals, as in [BS01, §4]; the inner
  product of the CGCWT carries the paper's `C_{t,m,α} = A_{m−1}^{−1} ∫ ψ̂ ψ̂‾/|u|ᵐ`, obtained from the
  transform with rotations through the `Spin(m)`-invariance of the radial wavelets; the GCGCWT is admissible
  under the paper's assumption that `P_k P̄_k` be real valued, and its Parseval formula takes `P_k ≠ 0`;
* the behaviour of `K_ν` near `0` in the printed form `π/(2 sin(π|ν|)) (1/(−|ν|)!) (2/x)^{|ν|}` holds for
  `|ν| ∉ ℤ` (the library also has `Γ(|ν|)/2 (2/x)^{|ν|}` for every `ν ≠ 0`); "the admissibility constant is
  finite" as the integrability of `|ψ̂|²/|u|ᵐ`;
* the moment, orthogonality and Fourier statements take `m ≥ 2` where the paper's standing `m > 1` is used,
  `m ≥ 1` elsewhere; the printed forms of the Errata are refuted at `m = 3`.

Not stated: the remarks on time–frequency analysis, the windowed Fourier transform of Gabor and the
two-dimensional CWT of Antoine et al. (pp. 2–3), the definitions of the Clifford group, of left and right
monogenicity and of the sets `M^±_{ℓ,r}(k)`, `𝓗(k)`, the remark that "radial" refers to the `SO(m)`-invariance
of the weight (p. 12), and "good candidates for mother wavelets".

The section *Errata* states the printed forms that the library refutes (`decisions.md` D25): the Parseval
formula on the line with `C_g` (p. 3; the integral over `a > 0` gives `C_g/2` for a real wavelet, as in [BSch]),
and the Funk–Hecke constant `A_{m−1}` for that of `S^{m−2}`, which carries the factor
`√π Γ((m − 1)/2)/Γ(m/2) ≠ 1` into Proposition 3 (p. 24) and the last display of its proof (p. 25), into (7)
(p. 26) and into `ψ̂ ψ̂‾` and `C_{t,m,k,α}` (p. 28), each refuted as printed.

This file is [BDeSS04b]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial
open scoped RealInnerProductSpace
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS04b

/-! ## §2: the continuous wavelet transform (pp. 3–7) -/

/-- **[BDeSS04b, §2]**, p. 3: an admissible `g ∈ L¹` has `∫ g = 0`. -/
theorem section_2_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSS04b, §2]**, p. 3: an admissible real `g ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_2_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSS04b, §2]**, p. 3: with vanishing moments up to degree `N` the CWT filters out polynomial
behaviour of the signal up to degree `N`. -/
theorem section_2_moments {g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq : q ∈ polyBelow 1 (N + 1)) (c : CliffordCoordVec 1) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin 1)) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow_eq_zero hg hq c ha b

/-! ## §3: Clifford analysis (pp. 7–12) -/

/-- **[BDeSS04b, §3]**, p. 7: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_3_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSS04b, §3]**, p. 8: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_3_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BDeSS04b, §3]**, p. 8: in `ℂ_m` the conjugation has `ī = −i`. -/
theorem section_3_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BDeSS04b, §3]**, p. 8: the inversion is the anti-involution with `eⱼ† = eⱼ`. -/
theorem section_3_inversion {m : ℕ} (j : Fin m) :
    CliffordAlgebra.reverse (euclideanCliffordGenerator j) = euclideanCliffordGenerator j :=
  CliffordAlgebra.reverse_ι _

/-- **[BDeSS04b, §3]**, p. 8: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_3_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BDeSS04b, §3]**, p. 8: every `s ∈ Spin(m)` is a product `ω₁ ⋯ ω₂ₗ` of an even number of unit
vectors. -/
theorem section_3_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) = (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_spinGroup hm s

/-- **[BDeSS04b, §3]**, p. 8: conversely every product `ω₁ ⋯ ω₂ₗ` of unit vectors lies in `Spin(m)`. -/
theorem section_3_spin_prod {m : ℕ} {w : List (Fin m → ℝ)} (he : Even w.length)
    (hw : ∀ u ∈ w, ∑ k, u k ^ 2 = 1) :
    (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod ∈ spinGroup (euclideanQuadraticForm m) :=
  list_prod_map_ι_mem_spinGroup he hw

/-- **[BDeSS04b, §3]**, p. 8: `Spin(m)` covers `SO(m)`. -/
theorem section_3_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BDeSS04b, §3]**, p. 8: the covering is two-fold. -/
theorem section_3_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔ (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

/-- **[BDeSS04b, §3]**, p. 9: the Dirac operator splits the Laplacian, `Δ_m = −∂²`. -/
theorem section_3_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSS04b, §3]**, p. 9: `Δ_{m+1} = (∂_{x₀} + ∂)(∂_{x₀} + ∂̄)`, on CK polynomials. -/
theorem section_3_laplace_ck {m : ℕ} (f : CKPolynomial m) : ckDirac (ckConjugateDirac f) = ckLaplacian f :=
  ckDirac_ckConjugateDirac f

/-- **[BDeSS04b, §3]**, p. 9: in spherical coordinates `x = rω` the Dirac operator is `∂ = ω(∂_r + Γ/r)`,
`x ≠ 0`. -/
theorem section_3_spherical {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BDeSS04b, §3]**, p. 9: the spherical Dirac operator `Γ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)`, as `−½ ∑_{i,j}`. -/
theorem section_3_angular {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    smoothAngular f x = -((1 / 2 : ℝ) • ∑ i, ∑ j,
      (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j)) *
          smoothAngularPart i j f x) :=
  smoothAngular_eq_sum_smoothAngularPart f x

/-- **[BDeSS04b, §3]**, p. 10: a real-analytic function on an open `Ω ⊆ ℝᵐ` has a CK extension, monogenic
on an `x₀`-normal neighbourhood of `Ω`. -/
theorem section_3_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm hΩ hf

/-- **[BDeSS04b, §3]**, p. 10: the CK extension is unique on an `x₀`-normal neighbourhood. -/
theorem section_3_ck_unique {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint m)} {U : Set (ℝ × EuclideanPoint m)}
    (hU : IsX0NormalNhd Ω U) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U) (h : ∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) :
    Set.EqOn F₁ F₂ U :=
  hU.eqOn_of_smoothCKMonogenicOnNhd hm h₁ h₂ h

/-- **[BDeSS04b, §3]**, p. 10: `zⱼ ⊙ zₖ = CK(xⱼxₖ) = ½(zⱼzₖ + zₖzⱼ)`. -/
theorem section_3_ck_product {m : ℕ} (j k : Fin m) :
    ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        ckFueterMonomial 1 (Finsupp.single j 1 + Finsupp.single k 1) ∧
      ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        (2 : ℝ)⁻¹ • (ckFueterVariable j * ckFueterVariable k + ckFueterVariable k * ckFueterVariable j) :=
  ckProduct_ckFueterVariable_eq_symmetrized j k

/-- **[BDeSS04b, §3]**, p. 11: for `P_k ∈ M⁺_ℓ(k)`, `Q_k(x) = x P_k(x)/|x|^{2k+m}` is a left outer spherical
monogenic of order `k` in `ℝᵐ ∖ {0}`. -/
theorem section_3_outer {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) :
    IsOuterSphericalMonogenic k fun y => (euclideanNorm y ^ (2 * k + m))⁻¹ •
      (CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordPolynomialRealize m P y) :=
  isOuterSphericalMonogenic_ι_mul_realize hP hPm

/-- **[BDeSS04b, §3]**, p. 11: `x P_k(x)/|x|^{2k+m} = ω P_k(ω)/r^{k+m−1}`, `x = rω ≠ 0`. -/
theorem section_3_outer_sphere {m k : ℕ} (hm : 1 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {x : EuclideanPoint m} (hx : x ≠ 0) :
    (euclideanNorm x ^ (2 * k + m))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        cliffordPolynomialRealize m P x) =
      (euclideanNorm x ^ (k + m - 1))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
        cliffordPolynomialRealize m P ((euclideanNorm x)⁻¹ • x)) :=
  ι_mul_realize_div_eq_sphere hm hP hx

/-- **[BDeSS04b, §3]**, p. 11: `M⁺_ℓ(k) ⊂ 𝓗(k)`. -/
theorem section_3_left_harmonic {m : ℕ} {f : CliffordPolynomial m} (hf : PolynomialMonogenic f) :
    PolynomialHarmonic f :=
  PolynomialMonogenic.polynomialHarmonic f hf

/-- **[BDeSS04b, §3]**, p. 11: `M⁺_r(k) ⊂ 𝓗(k)`. -/
theorem section_3_right_harmonic {m : ℕ} {f : CliffordPolynomial m} (hf : PolynomialRightMonogenic f) :
    PolynomialHarmonic f :=
  hf.polynomialHarmonic

/-! ## §4: the Clifford–Gegenbauer CWT (pp. 12–18) -/

/-- **[BDeSS04b, (1)–(2)]**, p. 12: the CK extension `F*` of `(1 + |x|²)^α`, monogenic on an `x₀`-normal
neighbourhood of `ℝᵐ`, `F*(0, x) = (1 + |x|²)^α`, with
`F*(x₀, x) = ∑_ℓ x₀^ℓ/ℓ! G_{ℓ,m,α}(x) (1 + |x|²)^{α−ℓ}` near each `(0, x)`, in coordinates. -/
theorem formula_1_2 {m : ℕ} (hm : m ≠ 0) (α : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = gegenbauerWeight α x • cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m
              (gegenbauerWeight (α - ℓ) x • (cliffordGegenbauerVec m 0 α ℓ x *
                cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x)))
            (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  exists_gegenbauer_ckExtension hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one α

/-- **[BDeSS04b, §4.1]**, p. 13: the recurrence relation
`G_{ℓ+1,m,α}(x) = −2(α − ℓ) G_{ℓ,m,α}(x) x − (1 + |x|²) ∂G_{ℓ,m,α}(x)`. -/
theorem section_4_1_recurrence {m : ℕ} (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m 0 α (ℓ + 1) x =
      -(2 * (α - ℓ)) • (cliffordGegenbauerVec m 0 α ℓ x * CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
        (1 + euclideanNormSq x) • smoothDirac (cliffordGegenbauerVec m 0 α ℓ) x :=
  cliffordGegenbauerVec_succ α ℓ x

/-- **[BDeSS04b, §4.1]**, p. 13: `G_{0,m,α} = 1`. -/
theorem section_4_1_initial {m : ℕ} (k : ℕ) (α : ℝ) (x : EuclideanPoint m) : cliffordGegenbauerVec m k α 0 x = 1 := by
  simp [cliffordGegenbauerVec, gegenbauerVector_zero]

/-- **[BDeSS04b, §4.1]**, p. 13: `G_{1,m,α}(x) = −2αx` and `G_{2,m,α}(x) = 2α(2(α − 1) + m)x² − 2αm`. -/
theorem section_4_1_first {m : ℕ} (α : ℝ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m 0 α 1 x = (-2 * α) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordGegenbauerVec m 0 α 2 x = (2 * α * (2 * (α - 1) + m)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 -
        (2 * α * m) • 1 := by
  simpa using cliffordGegenbauerVec_one_two (m := m) 0 α x

/-- **[BDeSS04b, §4.1]**, p. 13: `G_{3,m,α}(x) = −4α(α − 1)(2(α − 1) + m)x³ + 4α(α − 1)(m + 2)x` and
`G_{4,m,α}(x) = 4α(α − 1)(2(α − 1) + m)(2(α − 2) + m)x⁴ − 8α(α − 1)(m + 2)(2(α − 2) + m)x² + 4α(α − 1)m(m + 2)`. -/
theorem section_4_1_second {m : ℕ} (α : ℝ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m 0 α 3 x =
        (-4 * α * (α - 1) * (2 * (α - 1) + m)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 3 +
          (4 * α * (α - 1) * (m + 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordGegenbauerVec m 0 α 4 x =
        (4 * α * (α - 1) * (2 * (α - 1) + m) * (2 * (α - 2) + m)) •
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 4 -
          (8 * α * (α - 1) * (m + 2) * (2 * (α - 2) + m)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 +
            (4 * α * (α - 1) * m * (m + 2)) • 1 := by
  simpa using cliffordGegenbauerVec_three_four (m := m) 0 α x

/-- **[BDeSS04b, §4.1]**, p. 13: `G_{ℓ,m,k,α}` is a polynomial of degree at most `ℓ` in the vector variable. -/
theorem section_4_1_degree (μ α : ℝ) (ℓ : ℕ) : (gegenbauerVector μ α ℓ).natDegree ≤ ℓ :=
  natDegree_gegenbauerVector_le μ α ℓ

/-- **[BDeSS04b, §4.1]**, p. 13: the coefficient of `x^ℓ` in `G_{ℓ,m,k,α}` is `∏_{i<ℓ} −(2(α − i) + B_i)`,
`B_i = i` for even and `i + m + 2k − 1` for odd `i`, `μ = m + 2k`. -/
theorem section_4_1_top (μ α : ℝ) (ℓ : ℕ) :
    (gegenbauerVector μ α ℓ).coeff ℓ = ∏ i ∈ Finset.range ℓ, -(2 * (α - i) + vectorDiracConstant μ i) :=
  coeff_gegenbauerVector_self μ α ℓ

/-- **[BDeSS04b, §4.1]**, p. 13: `G_{2ℓ,m,α}` contains only even and `G_{2ℓ+1,m,α}` only odd powers of `x`. -/
theorem section_4_1_parity (μ α : ℝ) {ℓ j : ℕ} (h : Odd (j + ℓ)) : (gegenbauerVector μ α ℓ).coeff j = 0 :=
  coeff_gegenbauerVector_parity μ α h

/-- **[BDeSS04b, §4.1]**, p. 13: the Rodrigues formula
`G_{ℓ,m,α}(x) = (−1)^ℓ (1 + |x|²)^{ℓ−α} ∂^ℓ (1 + |x|²)^α`. -/
theorem section_4_1_rodrigues {m : ℕ} (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m 0 α ℓ x * cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x =
      ((-1) ^ ℓ * gegenbauerWeight (ℓ - α) x) • smoothDirac^[ℓ]
        (fun y => gegenbauerWeight α y • cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y) x :=
  cliffordGegenbauerVec_mul_eq_rodrigues ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one α ℓ x

/-- **[BDeSS04b, Proposition 1]**, p. 13: for `ℓ < t` and `2t < −2α − m + 1`,
`∫ Ḡ_{ℓ,m,α+ℓ}(x) G_{t,m,α+t}(x) (1 + |x|²)^α dV(x) = 0`. -/
theorem proposition_1 {m : ℕ} (hm : 0 < m) {ℓ t : ℕ} (hℓt : ℓ < t) {α : ℝ} (hα : 2 * (t : ℝ) < -2 * α - m + 1) :
    cliffordIntegral (fun x => gegenbauerWeight α x • (cliffordConj (cliffordGegenbauerVec m 0 (α + ℓ) ℓ x) *
      cliffordGegenbauerVec m 0 (α + t) t x)) = 0 :=
  cliffordIntegral_gegenbauerRadial_orthogonal hm hℓt hα

/-- **[BDeSS04b, proof of Proposition 1]**, p. 13: `∫ x^ℓ G_{t,m,α+t}(x) (1 + |x|²)^α dV(x) = 0` for `ℓ < t` and
`2t < −2α − m + 1`. -/
theorem proposition_1_proof {m : ℕ} (hm : 0 < m) {ℓ t : ℕ} (hℓt : ℓ < t) {α : ℝ}
    (hα : 2 * (t : ℝ) < -2 * α - m + 1) :
    cliffordIntegral (fun x => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ ℓ *
      (gegenbauerWeight α x • cliffordGegenbauerVec m 0 (α + t) t x)) = 0 :=
  cliffordIntegral_ι_pow_mul_gegenbauerRadial hm hℓt hα

/-- **[BDeSS04b, §4.2]**, p. 14: `ψ_{t,m,α}(x) = G_{t,m,α+t}(x)(1 + |x|²)^α = (−1)^t ∂^t (1 + |x|²)^{α+t}`. -/
theorem section_4_2_wavelet {m : ℕ} (t : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α x =
      (-1 : ℝ) ^ t • smoothDirac^[t] (fun y => gegenbauerWeight (α + t) y •
        cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y) x :=
  cliffordGegenbauerWavelet_eq ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one t α x

/-- **[BDeSS04b, §4.2]**, p. 14: zero momentum, `∫ G_{t,m,α+t}(x)(1 + |x|²)^α dV(x) = 0` for
`0 < t < (−2α − m + 1)/2`. -/
theorem section_4_2_zero_momentum {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    cliffordIntegral (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α) = 0 :=
  cliffordIntegral_cliffordGegenbauerWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht (by simpa using htα)

/-- **[BDeSS04b, §4.2]**, p. 14: the wavelets are `L¹ ∩ L²`-functions, for `0 < t < (−2α − m + 1)/2`. -/
theorem section_4_2_integrable {m : ℕ} {t : ℕ} {α : ℝ} (h : 2 * α + t + m < 0) :
    Integrable (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) ∧
      MemLp (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) 2 :=
  integrable_cliffordGegenbauerWaveletC ofClifford_one_mem_homogeneousCliffordSubmodule (by simpa using h)

/-- **[BDeSS04b, §4.2]**, p. 14: the wavelets are alternatively scalar and vector valued. -/
theorem section_4_2_scalar_vector {m : ℕ} (t : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α x =
      c • (if Even t then 1 else CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  cliffordGegenbauerWavelet_radial_parity t α x

/-- **[BDeSS04b, §4.2]**, p. 14: `0 < t < (−2α − m + 1)/2` forces `α < 0`. -/
theorem section_4_2_alpha_neg {m t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - m + 1) / 2) : α < 0 := by
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- **[BDeSS04b, §4.2]**, p. 15: the vanishing moments `∫ xʲ ψ_{t,m,α}(x) dV(x) = 0` for `0 ≤ j < −m − t − 2α`
and `j < t`. -/
theorem section_4_2_moments {m : ℕ} (hm : 0 < m) {j t : ℕ} (hjt : j < t) {α : ℝ}
    (hj : (j : ℝ) < -m - t - 2 * α) :
    cliffordIntegral (fun x => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j *
      cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one hjt (by simpa using hj)

/-- **[BDeSS04b, §4.2]**, p. 15: `ψ̂_{t,m,α}(u) = (−1)^t (iu)^t 𝓕[(1 + |x|²)^{α+t}](u)`, for `2(α + t) + m < 0`. -/
theorem section_4_2_fourier {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ} (htα : 2 * (α + t) + m < 0)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u =
      ((-1 : ℂ) ^ t * Complex.I ^ t * ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, u⟫)) *
        (((1 + ‖x‖ ^ 2) ^ (α + t) : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t) :=
  cliffordHat_cliffordGegenbauerWavelet_radial_eq_weight hm ht htα hu

/-- **[BDeSS04b, §4.2]**, p. 16: in spherical coordinates `x = rω`, `u = ρξ`,
`𝓕[(1 + |x|²)^β](u) = ∫₀^∞ (1 + r²)^β r^{m−1} ∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} dS(ω) dr`, `2β + m < 0`. -/
theorem section_4_2_polar {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 2 * β + m < 0) (ρ : ℝ) (ξ : unitSphere m) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, ρ • (ξ : EuclideanSpace ℝ (Fin m))⟫)) *
        (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) =
      ∫ r in Ioi (0 : ℝ), (((1 + r ^ 2) ^ β * r ^ (m - 1) : ℝ) : ℂ) *
        ∫ η : unitSphere m, Complex.exp (-(Complex.I * (r * ρ *
          ⟪(η : EuclideanSpace ℝ (Fin m)), (ξ : EuclideanSpace ℝ (Fin m))⟫))) ∂sphereMeasure m :=
  integral_cexp_mul_one_add_sq_rpow_polar hm hβ ρ ξ

/-- **[BDeSS04b, §4.2]**, p. 16, citing Stein–Weiss:
`∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} dS(ω) = (2π)^{m/2} J_{m/2−1}(rρ)/(r^{m/2−1} ρ^{m/2−1})`, `r, ρ > 0`. -/
theorem section_4_2_sphere {m : ℕ} (hm : 0 < m) (ξ : unitSphere m) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ η : unitSphere m, Complex.exp (-(Complex.I * (r * ρ *
        ⟪(η : EuclideanSpace ℝ (Fin m)), (ξ : EuclideanSpace ℝ (Fin m))⟫))) ∂sphereMeasure m =
      (((2 * π) ^ ((m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) (r * ρ) /
        (r ^ ((m : ℝ) / 2 - 1) * ρ ^ ((m : ℝ) / 2 - 1)) : ℝ) : ℂ) :=
  integral_sphere_cexp_neg_inner hm ξ hr hρ

/-- **[BDeSS04b, §4.2]**, p. 16: `𝓕[(1 + |x|²)^β](ρξ) = (2π)^{m/2} ρ^{(1−m)/2}
∫₀^∞ (1 + r²)^β r^{(m−1)/2} J_{m/2−1}(rρ) ρ^{1/2} r^{1/2} dr`, `2β + m < 0`, `ρ > 0`. -/
theorem section_4_2_bessel {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 2 * β + m < 0) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere m) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, ρ • (ξ : EuclideanSpace ℝ (Fin m))⟫)) *
        (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) =
      (((2 * π) ^ ((m : ℝ) / 2) * ρ ^ ((1 - (m : ℝ)) / 2) * ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ β *
        r ^ (((m : ℝ) - 1) / 2) * besselJ ((m : ℝ) / 2 - 1) (r * ρ) * ρ ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
  integral_cexp_mul_one_add_sq_rpow_bessel hm hβ hρ ξ

/-- **[BDeSS04b, §4.2]**, p. 16, citing Ditkin–Prudnikov: for `ν ≥ −1/2`, `s > ν + 1`, `ρ > 0`,
`∫₀^∞ r^{ν+1} (1 + r²)^{−s} J_ν(ρr) dr = ρ^{s−1} K_{ν−s+1}(ρ)/(2^{s−1} Γ(s))`. -/
theorem section_4_2_ditkin_prudnikov {ν s ρ : ℝ} (hν : -1 / 2 ≤ ν) (hs : ν + 1 < s) (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), r ^ (ν + 1) * (1 + r ^ 2) ^ (-s) * besselJ ν (ρ * r) =
      ρ ^ (s - 1) * macdonaldK (ν - s + 1) ρ / (2 ^ (s - 1) * Gamma s) :=
  integral_rpow_mul_one_add_sq_rpow_mul_besselJ hν hs hρ

/-- **[BDeSS04b, §4.2]**, p. 16: `𝓕[(1 + |x|²)^β](u) = (2π)^{m/2} 2^{β+1}/Γ(−β) |u|^{−m/2−β} K_{m/2+β}(|u|)`,
`2β + m < 0`, `u ≠ 0`. -/
theorem section_4_2_macdonald {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 2 * β + m < 0) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, u⟫)) * (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) =
      (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + 1) / Gamma (-β) * ‖u‖ ^ (-(m : ℝ) / 2 - β) *
        macdonaldK (m / 2 + β) ‖u‖ : ℝ) : ℂ) :=
  integral_cexp_mul_one_add_sq_rpow hm hβ hu

/-- **[BDeSS04b, (5)]**, p. 16: `ψ̂_{t,m,α}(u) = (−i)^t (2π)^{m/2} 2^{α+t+1}/Γ(−α − t) |u|^{−m/2−α−t}
K_{m/2+α+t}(|u|) u^t`, for `0 < t < (−2α − m + 1)/2`, `u ≠ 0`. -/
theorem formula_5 {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - m + 1) / 2)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u =
      ((-Complex.I) ^ t * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (α + t + 1) / Gamma (-α - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - α - t) * macdonaldK (m / 2 + α + t) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t) :=
  cliffordHat_cliffordGegenbauerWavelet_radial hm ht htα hu

/-- **[BDeSS04b, §4.3]**, p. 16: the Fourier transform of the family,
`ψ̂^{a,b}(u) = a^{m/2} e^{−i⟨b, u⟩} ψ̂(au)`, `a > 0`. -/
theorem section_4_3_family_fourier {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) {a : ℝ} (ha : 0 < a)
    (b u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (cliffordWaveletFamily ψ a b) u =
      (a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, u⟫)) • cliffordHat ψ (a • u)) :=
  (cliffordHat_cliffordWaveletFamily ψ ha b u).2

/-- **[BDeSS04b, §4.3]**, p. 17: the CGCWT `F_{t,m,α}(a, b) = ⟨ψ^{a,b}_{t,m,α}, f⟩ =
a^{−m/2} ∫ (ψ_{t,m,α}((x − b)/a))‾ f(x) dV(x)`. -/
theorem section_4_3_cwt {m : ℕ} (t : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    gegenbauerRadialCWT m t α f a b = ∫ x, cliffordPairingC m ((a ^ (-(m : ℝ) / 2)) •
      cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α) (a⁻¹ • (x - b))) (f x) :=
  gegenbauerRadialCWT_eq t α f a b

/-- **[BDeSS04b, §4.3]**, p. 17: `(ψ_{t,m,α}(x))‾ = Ḡ_{t,m,α+t}(x) (1 + |x|²)^α`, in `ℂ_m`. -/
theorem section_4_3_conjugate {m : ℕ} (t : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordDagger m (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α) x) =
      cliffordC m (gegenbauerWeight α (WithLp.ofLp x) •
        (cliffordConj (cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) (WithLp.ofLp x)) *
          cliffordConj (cliffordGegenbauerVec m 0 (α + t) t (WithLp.ofLp x)))) :=
  cliffordDagger_cliffordGegenbauerWavelet _ 0 t α x

/-- **[BDeSS04b, §4.3]**, p. 17: the Parseval formula `[F_{t,m,α}, G_{t,m,α}] = ⟨f, g⟩` with
`[F, G] = C_{t,m,α}^{−1} ∫_{ℝᵐ} ∫₀^∞ F̄(a, b) G(a, b) da/a^{m+1} dV(b)`, for Schwartz signals. -/
theorem section_4_3_parseval {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (gegenbauerRadialAdmissibility m t α) (gegenbauerRadialCWT m t α f)
      (gegenbauerRadialCWT m t α g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordWaveletBracket_gegenbauerRadialCWT hm ht htα f g

/-- **[BDeSS04b, §4.3]**, p. 17: `C_{t,m,α} = A_{m−1}^{−1} ∫ ψ̂_{t,m,α}(u) ψ̂‾_{t,m,α}(u)/|u|ᵐ dV(u)`. -/
theorem section_4_3_constant {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    (gegenbauerRadialAdmissibility m t α : ℂ) • cliffordC m 1 = ((sphereArea m)⁻¹ : ℝ) •
      ∫ u : EuclideanSpace ℝ (Fin m), (‖u‖ ^ m)⁻¹ • cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)
        (cliffordDagger m
          (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)) :=
  gegenbauerRadialAdmissibility_eq_integral hm ht htα

/-- **[BDeSS04b, §4.3]**, p. 17: `C_{t,m,α} = (2π)^m 2^{2α+2t+2}/(A_{m−1} Γ(−α − t)²)
∫ |u|^{−m−2α} |K_{m/2+α+t}(|u|)|²/|u|ᵐ dV(u)`. -/
theorem section_4_3_constant_norm {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    gegenbauerRadialAdmissibility m t α = (2 * π) ^ m * 2 ^ (2 * α + 2 * t + 2) / (sphereArea m * Gamma (-α - t) ^ 2) *
      ∫ u : EuclideanSpace ℝ (Fin m), ‖u‖ ^ (-(m : ℝ) - 2 * α) * macdonaldK (m / 2 + α + t) ‖u‖ ^ 2 / ‖u‖ ^ m :=
  gegenbauerRadialAdmissibility_eq_integral_norm hm ht htα

/-- **[BDeSS04b, §4.3]**, p. 17: `C_{t,m,α} = (2π)^m 2^{2α+2t+2}/Γ(−α − t)² ∫₀^∞ ρ^{−m−2α−1} |K_{m/2+α+t}(ρ)|² dρ`. -/
theorem section_4_3_constant_polar {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    gegenbauerRadialAdmissibility m t α = (2 * π) ^ m * 2 ^ (2 * α + 2 * t + 2) / Gamma (-α - t) ^ 2 *
      ∫ ρ in Ioi (0 : ℝ), ρ ^ (-(m : ℝ) - 2 * α - 1) * macdonaldK (m / 2 + α + t) ρ ^ 2 :=
  gegenbauerRadialAdmissibility_eq hm ht htα

/-- **[BDeSS04b, §4.3]**, p. 18: the admissibility constant is finite: `|ψ̂_{t,m,α}|²/|u|ᵐ` is integrable for
`0 < t < (−2α − m + 1)/2`. -/
theorem section_4_3_finite {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    Integrable fun u : EuclideanSpace ℝ (Fin m) =>
      ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u‖ ^ 2 /
        ‖u‖ ^ m :=
  integrable_norm_sq_cliffordHat_cliffordGegenbauerWavelet_div hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht (by simpa using htα)

/-- **[BDeSS04b, §4.3]**, p. 18: `K_ν(x) ≈ π/(2 sin(π|ν|)) (1/(−|ν|)!) (2/x)^{|ν|}` for `x → 0`, `|ν| ∉ ℤ`. -/
theorem section_4_3_macdonald_zero {ν : ℝ} (hν : ∀ n : ℤ, |ν| ≠ n) :
    Tendsto (fun x => macdonaldK ν x / (π / (2 * Real.sin (π * |ν|)) * (1 / Gamma (1 - |ν|)) *
      (2 / x) ^ |ν|)) (𝓝[>] 0) (𝓝 1) :=
  tendsto_macdonaldK_div_zero_sin hν

/-- **[BDeSS04b, §4.3]**, p. 18: for every `ν ≠ 0`, `K_ν(x) ≈ Γ(|ν|)/2 (2/x)^{|ν|}` for `x → 0`. -/
theorem section_4_3_macdonald_zero_gamma {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto (fun x => macdonaldK ν x / (Gamma |ν| / 2 * (2 / x) ^ |ν|)) (𝓝[>] 0) (𝓝 1) :=
  tendsto_macdonaldK_div_zero hν

/-- **[BDeSS04b, §4.3]**, p. 18: `K_ν(x) ≈ (π/(2x))^{1/2} e^{−x}` for `x → ∞`. -/
theorem section_4_3_macdonald_infinity (ν : ℝ) :
    Tendsto (fun x => macdonaldK ν x / ((π / (2 * x)) ^ (1 / 2 : ℝ) * Real.exp (-x))) atTop (𝓝 1) :=
  tendsto_macdonaldK_div_atTop ν

/-! ## §5: the generalized Clifford–Gegenbauer CWT (pp. 18–28) -/

/-- **[BDeSS04b, §5.1]**, p. 19: the CK extension `G*` of `(1 + |x|²)^α P_k(x)`,
`G*(x₀, x) = ∑_ℓ x₀^ℓ/ℓ! G_{ℓ,m,k,α}(x) (1 + |x|²)^{α−ℓ} P_k(x)`, near each `(0, x)`, in coordinates. -/
theorem section_5_1_ck {m k : ℕ} (hm : m ≠ 0) {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = gegenbauerWeight α x • cliffordPolynomialRealize m P x) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m
              (gegenbauerWeight (α - ℓ) x • (cliffordGegenbauerVec m k α ℓ x * cliffordPolynomialRealize m P x)))
            (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  exists_gegenbauer_ckExtension hm hP hPm α

/-- **[BDeSS04b, §5.1]**, p. 19: `G_{ℓ+1,m,k,α} P_k = −2(α − ℓ) x G_{ℓ,m,k,α} P_k − (1 + |x|²) ∂(G_{ℓ,m,k,α} P_k)`. -/
theorem section_5_1_recurrence {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m k α (ℓ + 1) x * cliffordPolynomialRealize m P x =
      -(2 * (α - ℓ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordGegenbauerVec m k α ℓ x *
          cliffordPolynomialRealize m P x) -
        (1 + euclideanNormSq x) •
          smoothDirac (fun y => cliffordGegenbauerVec m k α ℓ y * cliffordPolynomialRealize m P y) x :=
  cliffordGegenbauerVec_mul_succ hP hPm α ℓ x

/-- **[BDeSS04b, §5.1]**, p. 19:
`G_{2ℓ+1,m,k,α}(x) = −2(α − 2ℓ) x G_{2ℓ,m,k,α}(x) − (1 + |x|²) ∂G_{2ℓ,m,k,α}(x)`. -/
theorem section_5_1_recurrence_odd {m : ℕ} (k : ℕ) (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m k α (2 * ℓ + 1) x =
      -(2 * (α - (2 * ℓ : ℕ))) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordGegenbauerVec m k α (2 * ℓ) x) -
        (1 + euclideanNormSq x) • smoothDirac (cliffordGegenbauerVec m k α (2 * ℓ)) x :=
  cliffordGegenbauerVec_two_mul_add_one k α ℓ x

/-- **[BDeSS04b, §5.1]**, p. 20: `G_{2ℓ+2,m,k,α}(x) = −2(α − 2ℓ − 1) x G_{2ℓ+1,m,k,α}(x)
− (1 + |x|²)(2k x/|x|² G_{2ℓ+1,m,k,α}(x) + ∂G_{2ℓ+1,m,k,α}(x))`, `x ≠ 0`. -/
theorem section_5_1_recurrence_even {m : ℕ} (k : ℕ) (α : ℝ) (ℓ : ℕ) {x : EuclideanPoint m}
    (hx : euclideanNormSq x ≠ 0) :
    cliffordGegenbauerVec m k α (2 * ℓ + 2) x =
      -(2 * (α - (2 * ℓ + 1 : ℕ))) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          cliffordGegenbauerVec m k α (2 * ℓ + 1) x) -
        (1 + euclideanNormSq x) • ((2 * (k : ℝ)) • (((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
          cliffordGegenbauerVec m k α (2 * ℓ + 1) x) +
            smoothDirac (cliffordGegenbauerVec m k α (2 * ℓ + 1)) x) :=
  cliffordGegenbauerVec_two_mul_add_two k α ℓ hx

/-- **[BDeSS04b, §5.1]**, p. 20: `G_{1,m,k,α}(x) = −2αx`, `G_{2,m,k,α}(x) = 2α(2(α − 1) + 2k + m)x² − 2α(2k + m)`. -/
theorem section_5_1_first {m : ℕ} (k : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m k α 1 x = (-2 * α) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordGegenbauerVec m k α 2 x = (2 * α * (2 * (α - 1) + (m + 2 * k))) •
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 - (2 * α * (m + 2 * k)) • 1 :=
  cliffordGegenbauerVec_one_two k α x

/-- **[BDeSS04b, §5.1]**, p. 20: `G_{3,m,k,α}` and `G_{4,m,k,α}`, as printed. -/
theorem section_5_1_second {m : ℕ} (k : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m k α 3 x =
        (-4 * α * (α - 1) * (2 * (α - 1) + (m + 2 * k))) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 3 +
          (4 * α * (α - 1) * ((m + 2 * k) + 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordGegenbauerVec m k α 4 x =
        (4 * α * (α - 1) * (2 * (α - 1) + (m + 2 * k)) * (2 * (α - 2) + (m + 2 * k))) •
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 4 -
          (8 * α * (α - 1) * ((m + 2 * k) + 2) * (2 * (α - 2) + (m + 2 * k))) •
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 +
            (4 * α * (α - 1) * (m + 2 * k) * ((m + 2 * k) + 2)) • 1 :=
  cliffordGegenbauerVec_three_four k α x

/-- **[BDeSS04b, §5.1]**, p. 20: the generalized Clifford–Gegenbauer polynomials do not depend on the choice
of `P_k`: one real polynomial `g` in the vector variable has `G_{ℓ,m,k,α} P_k = g(x) P_k` for every `P_k ∈ M⁺_ℓ(k)`. -/
theorem section_5_1_independent {m : ℕ} (k : ℕ) (α : ℝ) (ℓ : ℕ) :
    ∃ g : ℝ[X], ∀ M : CliffordPolynomial m, M ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic M →
      ∀ x, ((-1) ^ ℓ * gegenbauerWeight (ℓ - α) x) •
        smoothDirac^[ℓ] (fun y => gegenbauerWeight α y • cliffordPolynomialRealize m M y) x =
          Polynomial.aeval (CliffordAlgebra.ι (euclideanQuadraticForm m) x) g * cliffordPolynomialRealize m M x :=
  exists_gegenbauer_independent k α ℓ

/-- **[BDeSS04b, (3)]**, p. 20: the Rodrigues formula
`G_{ℓ,m,k,α}(x) P_k(x) = (−1)^ℓ (1 + |x|²)^{ℓ−α} ∂^ℓ((1 + |x|²)^α P_k(x))`. -/
theorem formula_3 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m k α ℓ x * cliffordPolynomialRealize m P x =
      ((-1) ^ ℓ * gegenbauerWeight (ℓ - α) x) •
        smoothDirac^[ℓ] (fun y => gegenbauerWeight α y • cliffordPolynomialRealize m P y) x :=
  cliffordGegenbauerVec_mul_eq_rodrigues hP hPm α ℓ x

/-- **[BDeSS04b, Proposition 2]**, p. 21: for `ℓ < t` and `2t < −2α − m + 1 − k₁ − k₂`,
`∫ (1 + |x|²)^α P̄_{k₁}(x) Ḡ_{ℓ,m,k₁,α+ℓ}(x) G_{t,m,k₂,α+t}(x) P_{k₂}(x) dV(x) = 0`. -/
theorem proposition_2 {m k₁ k₂ : ℕ} (hm : 0 < m) {P₁ P₂ : CliffordPolynomial m}
    (hP₁ : P₁ ∈ homogeneousCliffordSubmodule m k₁) (hP₁m : PolynomialMonogenic P₁)
    (hP₂ : P₂ ∈ homogeneousCliffordSubmodule m k₂) (hP₂m : PolynomialMonogenic P₂) {ℓ t : ℕ} (hℓt : ℓ < t)
    {α : ℝ} (hα : 2 * (t : ℝ) < -2 * α - m + 1 - k₁ - k₂) :
    cliffordIntegral (fun x => gegenbauerWeight α x • (cliffordConj (cliffordPolynomialRealize m P₁ x) *
      cliffordConj (cliffordGegenbauerVec m k₁ (α + ℓ) ℓ x) *
        (cliffordGegenbauerVec m k₂ (α + t) t x * cliffordPolynomialRealize m P₂ x))) = 0 :=
  cliffordIntegral_gegenbauer_orthogonal hm hP₁ hP₁m hP₂ hP₂m hℓt hα

/-- **[BDeSS04b, proof of Proposition 2]**, p. 21: `∫ (1 + |x|²)^α P̄_{k₁}(x) x^ℓ G_{t,m,k₂,α+t}(x) P_{k₂}(x) dV(x) = 0`
for `ℓ < t` and `2t < −2α − m + 1 − k₁ − k₂`. -/
theorem proposition_2_proof {m k₁ k₂ : ℕ} (hm : 0 < m) {P₁ P₂ : CliffordPolynomial m}
    (hP₁ : P₁ ∈ homogeneousCliffordSubmodule m k₁) (hP₁m : PolynomialMonogenic P₁)
    (hP₂ : P₂ ∈ homogeneousCliffordSubmodule m k₂) (hP₂m : PolynomialMonogenic P₂) {ℓ t : ℕ} (hℓt : ℓ < t)
    {α : ℝ} (hα : 2 * (t : ℝ) < -2 * α - m + 1 - k₁ - k₂) :
    cliffordIntegral (fun x => gegenbauerWeight α x • (cliffordConj (cliffordPolynomialRealize m P₁ x) *
      CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ ℓ *
        (cliffordGegenbauerVec m k₂ (α + t) t x * cliffordPolynomialRealize m P₂ x))) = 0 :=
  cliffordIntegral_conj_mul_ι_pow_mul_gegenbauer hm hP₁ hP₁m hP₂ hP₂m hℓt hα

/-- **[BDeSS04b, §5.2]**, p. 23: `ψ_{t,m,k,α}(x) = (1 + |x|²)^α G_{t,m,k,α+t}(x) P_k(x) =
(−1)^t ∂^t((1 + |x|²)^{α+t} P_k(x))`. -/
theorem section_5_2_wavelet {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (t : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    cliffordGegenbauerWavelet m P k t α x =
      (-1 : ℝ) ^ t • smoothDirac^[t] (fun y => gegenbauerWeight (α + t) y • cliffordPolynomialRealize m P y) x :=
  cliffordGegenbauerWavelet_eq hP hPm t α x

/-- **[BDeSS04b, §5.2]**, p. 23: zero momentum, `∫ (1 + |x|²)^α G_{t,m,k,α+t}(x) P_k(x) dV(x) = 0` for
`0 < t < (−2α − m + 1 − k)/2`. -/
theorem section_5_2_zero_momentum {m k : ℕ} (hm : 0 < m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    cliffordIntegral (cliffordGegenbauerWavelet m P k t α) = 0 :=
  cliffordIntegral_cliffordGegenbauerWavelet hm hP hPm ht htα

/-- **[BDeSS04b, §5.2]**, p. 23: the wavelets are `L¹ ∩ L²`-functions, for `0 < t < (−2α − m + 1 − k)/2`. -/
theorem section_5_2_integrable {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    {t : ℕ} {α : ℝ} (h : 2 * α + t + k + m < 0) :
    Integrable (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) ∧
      MemLp (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) 2 :=
  integrable_cliffordGegenbauerWaveletC hP h

/-- **[BDeSS04b, §5.2]**, p. 23: the vanishing moments `∫ xʲ ψ_{t,m,k,α}(x) dV(x) = 0` for
`0 ≤ j < −m − t − 2α − k` and `j < t`. -/
theorem section_5_2_moments {m k : ℕ} (hm : 0 < m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {j t : ℕ} (hjt : j < t) {α : ℝ}
    (hj : (j : ℝ) < -m - t - 2 * α - k) :
    cliffordIntegral (fun x => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j * cliffordGegenbauerWavelet m P k t α x) =
      0 :=
  cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet hm hP hPm hjt hj

/-- **[BDeSS04b, Proposition 3]**, p. 24, corrected (see `proposition_3_printed`): for `S_k ∈ 𝓗(k)`, every real
`ν` and `x ≠ 0`, `S_k(∂)(|x|^{−ν} K_ν(|x|)) = (−1)^k S_k(x) |x|^{−ν−k} K_{ν+k}(|x|)`; the paper's
`ν = m/2 + α + t`. -/
theorem proposition_3 {m k : ℕ} {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S)
    (ν : ℝ) {x : EuclideanPoint m} (hx : x ≠ 0) :
    scalarPolynomialDiffOp S (fun y => euclideanNorm y ^ (-ν) * macdonaldK ν (euclideanNorm y)) x =
      (-1) ^ k * MvPolynomial.eval x S * (euclideanNorm x ^ (-ν - k) * macdonaldK (ν + k) (euclideanNorm x)) :=
  scalarPolynomialDiffOp_macdonald hS hH ν hx

/-- **[BDeSS04b, proof of Proposition 3]**, p. 24: Hecke's step,
`𝓕[S_k(x)(1 + |x|²)^β](y) = (2π)^{m/2} 2^{1+β} iᵏ/Γ(−β) S_k(∂_y)(|y|^{−m/2−β} K_{m/2+β}(|y|))`,
`2β + m + k < 0`, `y ≠ 0`. -/
theorem proposition_3_hecke {m k : ℕ} (hm : 0 < m) {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous k)
    (hH : ScalarHarmonic S) {β : ℝ} (hβ : 2 * β + m + k < 0) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫)) *
        (((1 + ‖x‖ ^ 2) ^ β * polyEval S x : ℝ) : ℂ) =
      Complex.I ^ k * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 + β) / Gamma (-β) *
        scalarPolynomialDiffOp S (fun z => euclideanNorm z ^ (-(m / 2 + β)) * macdonaldK (m / 2 + β) (euclideanNorm z))
          (WithLp.ofLp y) : ℝ) : ℂ) :=
  integral_cexp_mul_one_add_sq_rpow_mul_polyEval_eq_diffOp hm hS hH hβ hy

/-- **[BDeSS04b, proof of Proposition 3]**, p. 25, the last display, corrected (see
`proposition_3_fourier_printed`): `𝓕[S_k(x)(1 + |x|²)^β](y) = (−i)^k (2π)^{m/2} 2^{1+β}/Γ(−β) S_k(y)
|y|^{−m/2−β−k} K_{m/2+β+k}(|y|)`, `2β + m + k < 0`, `y ≠ 0`. -/
theorem proposition_3_fourier {m k : ℕ} (hm : 0 < m) {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous k)
    (hH : ScalarHarmonic S) {β : ℝ} (hβ : 2 * β + m + k < 0) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫)) *
        (((1 + ‖x‖ ^ 2) ^ β * polyEval S x : ℝ) : ℂ) =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 + β) / Gamma (-β) * polyEval S y *
        (‖y‖ ^ (-(m : ℝ) / 2 - β - k) * macdonaldK (m / 2 + β + k) ‖y‖) : ℝ) : ℂ) :=
  integral_cexp_mul_one_add_sq_rpow_mul_polyEval hm hS hH hβ hy

/-- **[BDeSS04b, proof of Proposition 3]**, p. 25: `P_k(t) = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}(t)`, `m ≥ 3`. -/
theorem proposition_3_legendre {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    dimLegendrePolynomial m k = Polynomial.C ((k.factorial : ℝ) * ((m - 3).factorial : ℝ) /
      ((k + m - 3).factorial : ℝ)) * gegenbauerPolynomial (((m : ℝ) - 2) / 2) k :=
  dimLegendrePolynomial_eq hm k

/-- **[BDeSS04b, proof of Proposition 3]**, p. 25: `C_k^λ(−x) = (−1)ᵏ C_k^λ(x)`. -/
theorem proposition_3_parity (μ : ℝ) (k : ℕ) (t : ℝ) :
    (gegenbauerPolynomial μ k).eval (-t) = (-1) ^ k * (gegenbauerPolynomial μ k).eval t :=
  gegenbauerPolynomial_eval_neg μ k t

/-- **[BDeSS04b, (7)]**, p. 26, corrected (see `formula_7_printed`): for `0 < t < (−2α − m + 1 − k)/2`, `m ≥ 2`
and `u ≠ 0`, `ψ̂_{t,m,k,α}(u) = (−i)^{t+k} (2π)^{m/2} 2^{α+t+1}/Γ(−α − t) |u|^{−m/2−α−t−k} K_{m/2+α+t+k}(|u|)
uᵗ P_k(u)`. -/
theorem formula_7 {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u =
      ((-Complex.I) ^ (t + k) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (α + t + 1) / Gamma (-α - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - α - t - k) * macdonaldK (m / 2 + α + t + k) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t *
          cliffordPolynomialRealize m P (WithLp.ofLp u)) :=
  cliffordHat_cliffordGegenbauerWavelet hm hP hPm ht htα hu

/-- **[BDeSS04b, §5.3]**, p. 26: the family `ψ^{a,b,s}_{t,m,k,α}(x) = a^{−m/2} s ψ_{t,m,k,α}(s̄(x − b)s/a) s̄`. -/
theorem section_5_3_family {m : ℕ} (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordSpinWaveletFamily (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s
        (cliffordCFun (cliffordGegenbauerWavelet m P k t α) (a⁻¹ • (spinSandwich s).symm (x - b))) :=
  gegenbauerWaveletFamily_apply P k t α a b s x

/-- **[BDeSS04b, §5.3]**, p. 26: the Fourier transform of the family,
`ψ̂^{a,b,s}(u) = a^{m/2} e^{−i⟨b, u⟩} s ψ̂(a s̄us) s̄`, `a > 0`. -/
theorem section_5_3_family_fourier {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (cliffordSpinWaveletFamily ψ a b s) u =
        Complex.exp (-(Complex.I * ⟪u, b⟫)) • cliffordHat (cliffordSpinWaveletFamily ψ a 0 s) u ∧
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 s) u =
        cliffordSpinConj s (cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm u)) ∧
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm u) =
        (a ^ ((m : ℝ) / 2)) • cliffordHat ψ (a • (spinSandwich s).symm u) :=
  ⟨(cliffordHat_cliffordSpinWaveletFamily ψ ha b s u).1, (cliffordHat_cliffordSpinWaveletFamily ψ ha b s u).2.1,
    (cliffordHat_cliffordSpinWaveletFamily ψ ha b s u).2.2.1⟩

/-- **[BDeSS04b, §5.3]**, p. 27: the GCGCWT `F_{t,m,k,α}(a, b, s) = ⟨ψ^{a,b,s}_{t,m,k,α}, f⟩`. -/
theorem section_5_3_cwt {m : ℕ} (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (s : spinGroup (euclideanQuadraticForm m)) :
    gegenbauerCWT m P k t α f a b s =
      ∫ x, cliffordPairingC m (cliffordSpinWaveletFamily (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) a b s x)
        (f x) :=
  gegenbauerCWT_eq P k t α f a b s

/-- **[BDeSS04b, §5.3]**, p. 27: `(ψ_{t,m,k,α}(x))‾ = (1 + |x|²)^α P̄_k(x) Ḡ_{t,m,k,α+t}(x)`, in `ℂ_m`. -/
theorem section_5_3_conjugate {m : ℕ} (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordDagger m (cliffordCFun (cliffordGegenbauerWavelet m P k t α) x) =
      cliffordC m (gegenbauerWeight α (WithLp.ofLp x) • (cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp x)) *
        cliffordConj (cliffordGegenbauerVec m k (α + t) t (WithLp.ofLp x)))) :=
  cliffordDagger_cliffordGegenbauerWavelet P k t α x

/-- **[BDeSS04b, §5.3]**, p. 27: the generalized Clifford–Gegenbauer wavelets are admissible under the assumption
that `P_k P̄_k` is real valued: `ψ ∈ L¹`, `ψ̂ ψ̂‾` is real valued and `|ψ̂|²/|u|ᵐ` is integrable. -/
theorem section_5_3_admissible {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1) :
    CliffordHatAdmissible (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) :=
  cliffordHatAdmissible_cliffordGegenbauerWavelet hm hP hPm ht htα hPP

/-- **[BDeSS04b, §5.3]**, p. 27: the Parseval formula, unnormalized,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F̄(a, b, s) G(a, b, s) da/a^{m+1} dV(b) ds = C_{t,m,k,α} ⟨f, g⟩`, Schwartz signals. -/
theorem section_5_3_parseval_integral {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (gegenbauerCWT m P k t α f a b s)
        (gegenbauerCWT m P k t α g a b s)) ∂spinHaar m =
      gegenbauerAdmissibility m P k t α • ∫ x, cliffordPairingC m (f x) (g x) :=
  integral_integral_gegenbauerCWT_pairing hm hP hPm ht htα hPP f g

/-- **[BDeSS04b, §5.3]**, p. 27: the Parseval formula `[F_{t,m,k,α}, G_{t,m,k,α}] = ⟨f, g⟩`, with
`[F, G] = C_{t,m,k,α}^{−1} ∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F̄ G da/a^{m+1} dV(b) ds` and `C_{t,m,k,α} = ∫ |ψ̂|²/|u|ᵐ`. -/
theorem section_5_3_parseval {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordSpinWaveletBracket m (gegenbauerAdmissibility m P k t α) (gegenbauerCWT m P k t α f)
      (gegenbauerCWT m P k t α g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_gegenbauerCWT hm hP hPm ht htα hP0 hPP f g

/-- **[BDeSS04b, §5.3]**, p. 27: the GCGCWT is an isometry,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |F(a, b, s)|² da/a^{m+1} dV(b) ds = C_{t,m,k,α} ∫ |f|²`, for Schwartz `f`. -/
theorem section_5_3_isometry {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖gegenbauerCWT m P k t α f a b s‖ ^ 2))
        ∂spinHaar m =
      ENNReal.ofReal (gegenbauerAdmissibility m P k t α * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_gegenbauerCWT hm hP hPm ht htα hPP f

/-- **[BDeSS04b, §5.3]**, p. 28, corrected (see `hat_mul_dagger_printed`): `ψ̂(u) ψ̂‾(u) = c(u)² uᵗ P_k(u) P̄_k(u)
(−u)ᵗ`, `c(u) = (2π)^{m/2} 2^{α+t+1}/Γ(−α − t) |u|^{−m/2−α−t−k} K_{m/2+α+t+k}(|u|)`, `u ≠ 0`. -/
theorem section_5_3_hat_mul_dagger {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)) =
      ((gegenbauerHatCoeff m k t α ‖u‖ ^ 2 : ℝ) : ℂ) • cliffordC m
        (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t *
          (cliffordPolynomialRealize m P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp u))) *
          (-CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u)) ^ t) :=
  cliffordHat_mul_dagger_cliffordGegenbauerWavelet hm hP hPm ht htα hu

/-- **[BDeSS04b, §5.3]**, p. 28: `ψ̂ ψ̂‾` is real valued at `u ≠ 0` iff `P_k(u) P̄_k(u)` is. -/
theorem section_5_3_reality {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    (∃ r : ℝ, cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)) =
          (r : ℂ) • cliffordC m 1) ↔
      ∃ r : ℝ, cliffordPolynomialRealize m P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp u)) =
        r • 1 :=
  exists_cliffordHat_mul_dagger_iff hm hP hPm ht htα hu

/-- **[BDeSS04b, §5.3]**, p. 28, corrected (see `admissibility_printed`): `C_{t,m,k,α} = (2π)^m 2^{2α+2t+2}/Γ(−α − t)²
∫₀^∞ |K_{m/2+α+t+k}(r)|² r^{−m−2α−1} dr ∫_{S^{m−1}} |P_k(ω)|² dS(ω)`. -/
theorem section_5_3_constant {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    gegenbauerAdmissibility m P k t α = gegenbauerAdmissibilityFactor m t α *
      (∫ r in Ioi (0 : ℝ), macdonaldK (m / 2 + α + t + k) r ^ 2 * r ^ (-(m : ℝ) - 2 * α - 1)) *
      ∫ ξ, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin m))))‖ ^ 2
        ∂sphereMeasure m :=
  gegenbauerAdmissibility_eq hm hP hPm ht htα

/-- **[BDeSS04b, §5.3]**, p. 28: the admissibility constant is finite for `0 < t < (−2α − m + 1 − k)/2`. -/
theorem section_5_3_finite {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    Integrable fun u : EuclideanSpace ℝ (Fin m) =>
      ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u‖ ^ 2 / ‖u‖ ^ m :=
  integrable_norm_sq_cliffordHat_cliffordGegenbauerWavelet_div hm hP hPm ht htα

/-- **[BDeSS04b, §5.3]**, p. 28: the admissibility constant is positive for `P_k ≠ 0`. -/
theorem section_5_3_positive {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0) :
    0 < gegenbauerAdmissibility m P k t α :=
  gegenbauerAdmissibility_pos hm hP hPm ht htα hP0

/-! ## Errata -/

/-- **[BDeSS04b, §2]**, p. 3, the Parseval formula on the line as printed, with `C_g = ∫ |ĝ|²/|ξ| dξ`, is false:
for the first Hermite wavelet the integral over `a > 0` is `(C_g/2) ⟨f, g⟩` ([BSch]). -/
theorem section_2_parseval_printed :
    ¬ ∀ f g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1),
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet 1 x : ℂ))
        (cliffordWaveletTransform (hermiteWaveletLine 1) f) (cliffordWaveletTransform (hermiteWaveletLine 1) g) =
        ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_hermiteWaveletLine_printed le_rfl

/-- **[BDeSS04b, Proposition 3]**, p. 24, as printed: with the constant `Γ((m − 1)/2) A_{m−1}/(2π^{(m−1)/2})`
(`= 2` at `m = 3`), the identity is false at `m = 3`, `k = 1`, `S₁ = x₁`, for every `ν`. -/
theorem proposition_3_printed (ν : ℝ) :
    ¬ ∀ x : EuclideanPoint 3, x ≠ 0 →
      scalarPolynomialDiffOp (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ)
          (fun y => euclideanNorm y ^ (-ν) * macdonaldK ν (euclideanNorm y)) x =
        (-1) ^ 1 * Real.Gamma ((3 - 1) / 2) * sphereArea 3 / (2 * π ^ (((3 : ℝ) - 1) / 2)) *
          MvPolynomial.eval x (MvPolynomial.X 0) *
            (euclideanNorm x ^ (-ν - 1) * macdonaldK (ν + 1) (euclideanNorm x)) :=
  not_forall_scalarPolynomialDiffOp_macdonald_printed ν

/-- **[BDeSS04b, proof of Proposition 3]**, p. 25, the last display as printed: with
`2^{m/2+β} √π Γ((m − 1)/2) A_{m−1}` for `(2π)^{m/2} 2^{1+β}`, it is false at `m = 3`, `k = 0`, `S₀ = 1`, `β < −3/2`. -/
theorem proposition_3_fourier_printed {β : ℝ} (hβ : 2 * β + 3 < 0) :
    ¬ ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 →
      ∫ x : EuclideanSpace ℝ (Fin 3), Complex.exp (-(Complex.I * ⟪x, y⟫)) *
          (((1 + ‖x‖ ^ 2) ^ β * polyEval (1 : MvPolynomial (Fin 3) ℝ) x : ℝ) : ℂ) =
        (-Complex.I) ^ 0 * ((2 ^ ((3 : ℝ) / 2 + β) * √π * Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-β) *
          polyEval (1 : MvPolynomial (Fin 3) ℝ) y *
            (‖y‖ ^ (-(3 : ℝ) / 2 - β - 0) * macdonaldK (β + 0 + 3 / 2) ‖y‖) : ℝ) : ℂ) :=
  not_forall_integral_cexp_mul_one_add_sq_rpow_mul_polyEval_printed hβ

/-- **[BDeSS04b, (7)]**, p. 26, as printed: with `√π 2^{α+t+m/2} Γ((m − 1)/2) A_{m−1}` for `(2π)^{m/2} 2^{α+t+1}`,
the Fourier transform of the generalized wavelets is false at `m = 3`, at every `u ≠ 0` with `P_k(u) ≠ 0`. -/
theorem formula_7_printed {k : ℕ} {P : CliffordPolynomial 3} (hP : P ∈ homogeneousCliffordSubmodule 3 k)
    (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - 3 + 1 - k) / 2)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hPu : cliffordPolynomialRealize 3 P (WithLp.ofLp u) ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet 3 P k t α)) u ≠
      ((-Complex.I) ^ (t + k) * ((√π * 2 ^ (α + t + 3 / 2) * Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-α - t) *
        ‖u‖ ^ (-(3 : ℝ) / 2 - α - t - k) * macdonaldK (3 / 2 + α + t + k) ‖u‖ : ℝ) : ℂ)) •
        cliffordC 3 (CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u) ^ t *
          cliffordPolynomialRealize 3 P (WithLp.ofLp u)) :=
  cliffordHat_cliffordGegenbauerWavelet_ne_printed hP hPm ht htα hu hPu

/-- **[BDeSS04b, §5.3]**, p. 28, `ψ̂ ψ̂‾` as printed: with `π 2^{2α+2t+m}(Γ((m − 1)/2) A_{m−1}/Γ(−α − t))²` for
`(2π)^m 2^{2α+2t+2}/Γ(−α − t)²`, the display is false at `m = 3`, at every `u ≠ 0` with `P_k(u) ≠ 0`. -/
theorem hat_mul_dagger_printed {k : ℕ} {P : CliffordPolynomial 3} (hP : P ∈ homogeneousCliffordSubmodule 3 k)
    (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - 3 + 1 - k) / 2)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hPu : cliffordPolynomialRealize 3 P (WithLp.ofLp u) ≠ 0) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet 3 P k t α)) u)
        (cliffordDagger 3 (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet 3 P k t α)) u)) ≠
      ((π * 2 ^ (2 * α + 2 * t + 3) * (Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-α - t)) ^ 2 *
        macdonaldK (3 / 2 + α + t + k) ‖u‖ ^ 2 * ‖u‖ ^ (-(3 : ℝ) - 2 * α - 2 * t - 2 * k) : ℝ) : ℂ) •
        cliffordC 3 (CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u) ^ t *
          (cliffordPolynomialRealize 3 P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize 3 P (WithLp.ofLp u))) *
          (-CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u)) ^ t) :=
  cliffordHat_mul_dagger_cliffordGegenbauerWavelet_ne_printed hP hPm ht htα hu hPu

/-- **[BDeSS04b, §5.3]**, p. 28, `C_{t,m,k,α}` as printed: with `π 2^{2α+2t+m}(Γ((m − 1)/2) A_{m−1}/Γ(−α − t))²`,
the spherical form is false at `m = 3` for every admissible `t`, `α` and `P_k ≠ 0` (it is four times the constant). -/
theorem admissibility_printed {k : ℕ} {P : CliffordPolynomial 3} (hP : P ∈ homogeneousCliffordSubmodule 3 k)
    (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - 3 + 1 - k) / 2)
    (hP0 : ∃ x, cliffordPolynomialRealize 3 P x ≠ 0) :
    gegenbauerAdmissibility 3 P k t α ≠ π * 2 ^ (2 * α + 2 * t + 3) *
      (Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-α - t)) ^ 2 *
      (∫ r in Ioi (0 : ℝ), macdonaldK (3 / 2 + α + t + k) r ^ 2 * r ^ (-(3 : ℝ) - 2 * α - 1)) *
      ∫ ξ, ‖cliffordC 3 (cliffordPolynomialRealize 3 P (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin 3))))‖ ^ 2
        ∂sphereMeasure 3 :=
  gegenbauerAdmissibility_ne_printed hP hPm ht htα hP0

end CliffordAnalysis.BDeSS04b
