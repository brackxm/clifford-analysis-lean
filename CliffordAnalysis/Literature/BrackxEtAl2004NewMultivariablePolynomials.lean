/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.JacobiPolynomialLine
public import ClassicalAnalysis.SpecialFunctions.LaguerreCompleteness
public import ClassicalAnalysis.SpecialFunctions.LaguerreRodrigues
public import CliffordAnalysis.Transform.CKGeneratedWavelet
public import CliffordAnalysis.Transform.CliffordHermiteWaveletSignals
public import CliffordAnalysis.Transform.CliffordLaguerreCWT
public import CliffordAnalysis.Transform.HermiteWaveletLine
public import CliffordAnalysis.Spherical.Spin.PinSurjective

/-!
# [BDeSS04c]: New multivariable polynomials and their associated continuous wavelet transform

F. Brackx, N. De Schepper and F. Sommen, "New multivariable polynomials and their associated continuous wavelet
transform in the framework of Clifford analysis," in Le Hung Son, W. Tutschke and S. Jain (eds.), *Methods of
Complex and Clifford Analysis* (Proceedings of ICAM, Hanoi, August 2004), SAS International Publications, Delhi,
2004, 275–294 (Zbl 1101.42017; no DOI found).  Read in full in the authors' 17-page preprint in the format of
*Computational Methods and Function Theory* ("Volume 00 (0000)", PDF of 2004-05-13) and its LaTeX source; the
docstrings give the preprint's pages.  §1, pp. 1–2: introduction.  §2, pp. 2–3: the one-dimensional CWT.  §3,
pp. 3–5: Clifford analysis and the CK extension (1).  §4.1, pp. 5–6: the general construction of the polynomials.
§4.2, pp. 6–7: their CWT, (2)–(4), the general and the `Spin(m)`-invariant case.  §5, pp. 8–16: the Clifford–Hermite
(§5.1), Clifford–Gegenbauer (§5.2) and Clifford–Laguerre (§5.3) polynomials and wavelets as applications.  The
paper has no numbered statements and the displays (1)–(4); every claim-making display is stated.

The setting.  `ℝ_{0,m}` is `EuclideanCliffordAlgebra m`, the vector variable `x` is
`CliffordAlgebra.ι (euclideanQuadraticForm m) x`; `ℂ_m` is `CliffordCoordVec m` with the conjugation `λ ↦ λ̄`
(`cliffordDagger`, `ēⱼ = −eⱼ`, `ī = −i`) and the product `cliffordCoordMul`, `a ∈ ℝ_{0,m}` read in `ℂ_m` is
`cliffordC m a` and an `ℝ_{0,m}`-valued function `cliffordCFun F`; `F(f)(ξ) = ∫ e^{−i⟨x, ξ⟩} f(x) dV(x)` is
`cliffordHat`; `A_m`, the area of `S^{m−1}`, is `sphereArea m` (so the paper's `A_{m−1}` is `sphereArea (m − 1)`, the
area of `S^{m−2}`); `Spin(m)` is mathlib's `spinGroup` with the Haar measure `spinHaar m`; the CK extension of a
real-analytic `F` is a `SmoothCKMonogenicOnNhd` function on an `x₀`-normal neighbourhood (`IsX0NormalNhd`); the
generated functions `(−∂)ˡ F` of §4.1 are `ckGenerated F ℓ`; a left inner spherical monogenic `P_k` is a Clifford
polynomial homogeneous of degree `k` and monogenic, of degree at most `d` in `cliffordPolyDegreeLE m d`; the CWT is
`cliffordSpinWaveletTransform` (with rotations) or `cliffordWaveletTransform` (without), `[F, G]`
`cliffordSpinWaveletBracket` or `cliffordWaveletBracket`.  The radial and generalized Clifford–Hermite polynomials
`H_{ℓ,m,k}` are `cliffordHermiteRadial m k ℓ`, the wavelets `cliffordHermiteWavelet m t`, `cliffordHermiteWaveletC m t`
and `genCliffordHermiteWaveletSchwartz m P k t`, `C_{t,m}` `cliffordHermiteAdmissibility m t`; `(1 + |x|²)^α` is
`gegenbauerWeight α`, `G_{ℓ,m,k,α}` `cliffordGegenbauerVec m k α ℓ`, `ψ_{t,m,k,α}` `cliffordGegenbauerWavelet m P k t α`
(`P = 1`, `k = 0` the radial ones), the CWTs `gegenbauerRadialCWT`, `gegenbauerCWT`, their constants
`gegenbauerRadialAdmissibility`, `gegenbauerAdmissibility`, `K_ν` `macdonaldK ν`; `P^±` are `heavisidePos`,
`heavisideNeg`, the real and imaginary parts `½ e^{−r} r^α`, `½ e^{−r} r^{α−1} x` of `e^{−|x|}|x|^α P⁺`
`laguerreSeedRe`, `laguerreSeedIm`, `L^{±,±}_{ℓ,m,α}` `laguerreCliffordPP`, `…PM`, `…MP`, `…MM`, their combinations with
`P^±` `laguerreCombC`, `laguerreCombNegC`, `ψ_{t,m,α}` `laguerreWaveletC m t α`, the CLCWT `laguerreCWT`, `C_{t,m,α}`
`laguerreAdmissibility`.  The classical `H_n`, `C_n^λ`, `L_n^{(α)}` are mathlib's `hermite n`, `gegenbauerPolynomial λ n`
and `generalizedLaguerre α n`.

Where the formal statement departs from the paper:

* §2's one-dimensional CWT is the case `m = 1` of the Clifford transform; its admissibility is
  `CliffordWaveletAdmissible ψ C`, with `C_ψ = ∫ |ψ̂(u)|²/|u| du = 2C`;
* the CK extension lives on an `x₀`-normal neighbourhood and its series holds near each `(0, x)`, in coordinates;
* §4.1 states its steps in words; they are stated for every real-analytic weight: the existence and the series (1),
  the Rodrigues formula as the identification of the coefficients `Q_ℓ` of any series expansion of `F*` with
  `(−∂)ˡ F`, the recurrence relation `Q_{ℓ+1} = −∂Q_ℓ`, and the orthogonality relation as
  `∫ R̄ (−∂)ᵗ F dV = 0` for every Clifford polynomial `R` of degree `< t`, under a polynomial decay of the
  `(−∂)ʲ F`, `j < t` (Stokes's theorem as integration by parts); the special weights of §5 are then equalities of
  `(−∂)ˡ F` with the library's polynomials;
* §4.2's mother wavelets and signals are Schwartz functions (the paper takes `ψ ∈ L¹ ∩ L²`, `f ∈ L₂`), as in
  [BS01, §4]; the Clifford–Gegenbauer and Clifford–Laguerre wavelets, which are not Schwartz, are covered by the
  library's `L¹` version (`CliffordHatAdmissible`); the inner product display is stated for every constant `C`;
* §4.2.2's condition (i) "radial symmetric" is read with the real-valuedness of §4.2.1 (i): its constant
  `C_ψ = A_m^{−1} ∫ F(ψ) F(ψ)‾/|ξ|ᵐ` is compared with `+∞`, so is real;
* "polynomial of degree `ℓ`" for `G_{ℓ,m,α}` is read as degree at most `ℓ` (the top coefficient can vanish, as at
  `α = 0`); "polynomial of alternative degree `2ℓ − 1` and `2ℓ − 2`" for `L^{+,−}` as in [BDeSS04];
* the Clifford–Laguerre statements take `m ≥ 2` (the paper's standing `m > 1`), their Rodrigues formulas hold off the
  origin; "in order that `ψ` is also `L²` we have to make the restriction `α > −m/2`" is read as a sufficient
  condition, and the restriction `α ≠ −2t − 1, −2t − 2, …` for the finiteness of `C_{t,m,α}` is not needed under
  `α > −m/2` (both as in [BDeSS04]);
* "the Clifford–Gegenbauer CWT is an isometry" (pp. 13, 14) and the Clifford–Hermite CWT (p. 9) are the Parseval
  formulas and the isometries for Schwartz signals, the latter also into `L²(ℝ₊ × ℝᵐ, C_{t,m}^{−1} a^{−(m+1)})`;
* the classical Rodrigues formula of `C_n^λ` is stated for `λ ≠ 0` (at `λ = 0` the printed `Γ(2λ)` has a pole), its
  orthogonal basis as a Hilbert basis of the normalized polynomials, "a special case of the Jacobi polynomials" as
  `C_n^λ = (2λ)_n/(λ + 1/2)_n P_n^{(λ−1/2, λ−1/2)}`.

Not stated: the introduction and the remarks on applications (pp. 1–3, the benchmark tests of p. 9); the
definitions (wavelet family on the line, `k`-vectors, the identification of `ℝ^{m+1}`, left and right
monogenicity, the Dirac and Cauchy–Riemann operators, `x₀`-normal neighbourhoods, inner and outer spherical
monogenics, the Fourier transform, the transforms and inner products); "in view of the asymptotic behaviour of the
Macdonald function" (pp. 13, 14), a reason, not a claim.

The section *Errata* states the printed form that the library refutes (`decisions.md` D25): the Parseval formula on
the line with `C_ψ` (p. 3), where the integral over `a > 0` gives `C_ψ/2`, as in [BDeSS06d].  The constants with
`A_{m−1}` (pp. 10, 11, 14) hold as printed here, the paper defining `A_m` as the area of `S^{m−1}`: the slip of
[BDeSS04b] does not recur.

This file is [BDeSS04c]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial
open scoped RealInnerProductSpace
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS04c

/-! ## §2: the continuous wavelet transform (pp. 2–3) -/

/-- **[BDeSS04c, §2]**, p. 2: an admissible `ψ ∈ L¹` has `∫ ψ = 0`. -/
theorem section_2_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSS04c, §2]**, p. 2: `ψ` must be an oscillating function. -/
theorem section_2_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSS04c, §2]**, p. 3: with vanishing moments up to degree `N` the CWT filters out polynomial behaviour of
the signal up to degree `N`. -/
theorem section_2_moments {g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq : q ∈ polyBelow 1 (N + 1)) (c : CliffordCoordVec 1) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin 1)) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow_eq_zero hg hq c ha b

/-- **[BDeSS04c, §2]**, p. 2: the admissibility constant `C_ψ = ∫ |ψ̂(u)|²/|u| du = 2C`. -/
theorem section_2_constant {ψ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) :
    ∫ u : EuclideanSpace ℝ (Fin 1), ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ 1 = 2 * C :=
  (integral_norm_sq_unitary_cliffordHat_div_one hψ).1

/-- **[BDeSS04c, §2]**, p. 3, corrected (see `section_2_parseval_printed`): the Parseval formula `[F, G] = ⟨f, g⟩`,
with the constant `C = C_ψ/2`. -/
theorem section_2_parseval {ψ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0) (f g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)) :
    cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      ∫ x, cliffordPairingC 1 (f x) (g x) :=
  cliffordWaveletBracket_eq (m := 1) one_pos hψ hC f g

/-- **[BDeSS04c, §2]**, p. 3: the CWT is an isometry, `∫₀^∞ ∫ |F(a, b)|² db da/a² = C ∫ |f|²`. -/
theorem section_2_isometry {ψ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)) :
    ∫ a in Ioi (0 : ℝ), (a ^ (1 + 1))⁻¹ * ∫ b, ‖cliffordWaveletTransform ψ f a b‖ ^ 2 = C * ∫ x, ‖f x‖ ^ 2 :=
  integral_inv_mul_integral_norm_sq_cliffordWaveletTransform (m := 1) one_pos hψ f

/-! ## §3: Clifford analysis (pp. 3–5) -/

/-- **[BDeSS04c, §3]**, p. 4: `eⱼ² = −1` and `eⱼeₖ + eₖeⱼ = 0`, `j ≠ k`. -/
theorem section_3_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSS04c, §3]**, p. 4: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_3_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BDeSS04c, §3]**, p. 4: in `ℂ_m`, `ī = −i`. -/
theorem section_3_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BDeSS04c, §3]**, p. 4: the vector variable `x = ∑ eⱼxⱼ`. -/
theorem section_3_vector {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      ∑ i, x i • CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) :=
  ι_eq_sum_smul_generator x

/-- **[BDeSS04c, §3]**, p. 4: every `s ∈ Spin(m)` is a product `ω₁ ⋯ ω₂ₗ` of an even number of unit vectors. -/
theorem section_3_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) = (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_spinGroup hm s

/-- **[BDeSS04c, §3]**, p. 4: conversely every product `ω₁ ⋯ ω₂ₗ` of unit vectors lies in `Spin(m)`. -/
theorem section_3_spin_prod {m : ℕ} {w : List (Fin m → ℝ)} (he : Even w.length)
    (hw : ∀ u ∈ w, ∑ k, u k ^ 2 = 1) :
    (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod ∈ spinGroup (euclideanQuadraticForm m) :=
  list_prod_map_ι_mem_spinGroup he hw

/-- **[BDeSS04c, §3]**, p. 4: `Spin(m)` covers `SO(m)`. -/
theorem section_3_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BDeSS04c, §3]**, p. 4: the covering is two-fold. -/
theorem section_3_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔ (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

/-- **[BDeSS04c, §3]**, p. 4: the rotation of `s ∈ Spin(m)` is `T(x) = s x s̄ = (−s) x (−s̄)`. -/
theorem section_3_rotation {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanVec (spinSandwich s x) =
        (s : EuclideanCliffordAlgebra m) * euclideanVec x * star (s : EuclideanCliffordAlgebra m) ∧
      (s : EuclideanCliffordAlgebra m) * euclideanVec x * star (s : EuclideanCliffordAlgebra m) =
        -(s : EuclideanCliffordAlgebra m) * euclideanVec x * star (-(s : EuclideanCliffordAlgebra m)) :=
  ⟨euclideanVec_spinSandwich s x, by rw [star_neg, neg_mul, neg_mul_neg]⟩

/-- **[BDeSS04c, §3]**, pp. 4–5: a real-analytic function on an open `Ω ⊆ ℝᵐ` has a CK extension, monogenic on an
`x₀`-normal neighbourhood of `Ω`. -/
theorem section_3_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm hΩ hf

/-- **[BDeSS04c, §3]**, p. 4: the CK extension is unique on an `x₀`-normal neighbourhood. -/
theorem section_3_ck_unique {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint m)} {U : Set (ℝ × EuclideanPoint m)}
    (hU : IsX0NormalNhd Ω U) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U) (h : ∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) :
    Set.EqOn F₁ F₂ U :=
  hU.eqOn_of_smoothCKMonogenicOnNhd hm h₁ h₂ h

/-- **[BDeSS04c, (1)]**, p. 5: the CK extension is `F(x₀, x) = ∑ₗ (−1)ˡ x₀ˡ/ℓ! ∂ˡ f(x)` near `x₀ = 0`, in
coordinates. -/
theorem formula_1 {m : ℕ} (hm : m ≠ 0) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ y ∈ Ω, F (0, y) = f y) {x : EuclideanPoint m} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun k => (t ^ k / k.factorial) •
          euclideanCliffordCoordinateEquiv m ((fun g => -smoothDirac g)^[k] f x))
        (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU hF hΩ hf hx hxU

/-- **[BDeSS04c, §3]**, p. 5: the Clifford–Heaviside functions satisfy `P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`,
`(P⁺)² = P⁺`, `(P⁻)² = P⁻`, `x ≠ 0`. -/
theorem section_3_heaviside {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    heavisidePos m x + heavisideNeg m x = cliffordC m 1 ∧
      cliffordCoordMul (heavisidePos m x) (heavisideNeg m x) = 0 ∧
      cliffordCoordMul (heavisideNeg m x) (heavisidePos m x) = 0 ∧
      cliffordCoordMul (heavisidePos m x) (heavisidePos m x) = heavisidePos m x ∧
      cliffordCoordMul (heavisideNeg m x) (heavisideNeg m x) = heavisideNeg m x :=
  heaviside_relations hx

/-! ## §4.1: the new polynomials, general procedure (pp. 5–6) -/

/-- **[BDeSS04c, §4.1]**, p. 5: the CK extension `F*` of a weight `F`, real-analytic on an open `Ω`, exists on an
`x₀`-normal neighbourhood of `Ω`, is left monogenic there, restricts to `F` on `Ω`, and generates the functions
`(−∂)ˡ F`: `F*(x₀, x) = ∑ₗ x₀ˡ/ℓ! (−∂)ˡ F(x)` near each `(0, x)`, in coordinates, `m ≥ 1`. -/
theorem section_4_1_ck_extension {m : ℕ} (hm : m ≠ 0) {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hF : ∀ y ∈ Ω, HasMultiPowerSeriesAt F y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ Fs : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd Fs U ∧ (∀ x ∈ Ω, Fs (0, x) = F x) ∧
        ∀ x ∈ Ω, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m (ckGenerated F ℓ x))
            (euclideanCliffordCoordinateEquiv m (Fs (t, x))) :=
  exists_ckExtension_hasSum_ckGenerated hm hΩ hF

/-- **[BDeSS04c, §4.1]**, p. 6: **the Rodrigues formula**, from (1): if the CK extension `F*` of `F` is near `(0, x)`
the series `∑ₗ x₀ˡ/ℓ! Q_ℓ`, then `Q_ℓ = (−∂)ˡ F(x) = (−1)ˡ ∂ˡ F(x)` for every `ℓ`. -/
theorem section_4_1_rodrigues {m : ℕ} (hm : m ≠ 0) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {Fs : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hFs : SmoothCKMonogenicOnNhd Fs U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ y ∈ Ω, Fs (0, y) = F y) {x : EuclideanPoint m} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U)
    {Q : ℕ → EuclideanCliffordAlgebra m} {r : ℝ} (hr : 0 < r)
    (hQ : ∀ t : ℝ, |t| < r → HasSum (fun ℓ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m (Q ℓ))
      (euclideanCliffordCoordinateEquiv m (Fs (t, x)))) (ℓ : ℕ) :
    Q ℓ = ckGenerated F ℓ x :=
  eq_ckGenerated_of_hasSum hm hU hFs hΩ hf hx hxU hr hQ ℓ

/-- **[BDeSS04c, §4.1]**, p. 6: the Rodrigues formula for polynomials with weights: if near `(0, x)` the CK
extension is `∑ₗ x₀ˡ/ℓ! W_ℓ p_ℓ` with real `W_ℓ ≠ 0`, then `p_ℓ = (−1)ˡ W_ℓ⁻¹ ∂ˡ F(x)`. -/
theorem section_4_1_rodrigues_weight {m : ℕ} (hm : m ≠ 0) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {Fs : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hFs : SmoothCKMonogenicOnNhd Fs U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ y ∈ Ω, Fs (0, y) = F y) {x : EuclideanPoint m} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U)
    {W : ℕ → ℝ} (hW : ∀ ℓ, W ℓ ≠ 0) {p : ℕ → EuclideanCliffordAlgebra m} {r : ℝ} (hr : 0 < r)
    (hQ : ∀ t : ℝ, |t| < r → HasSum (fun ℓ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m (W ℓ • p ℓ))
      (euclideanCliffordCoordinateEquiv m (Fs (t, x)))) (ℓ : ℕ) :
    p ℓ = ((-1 : ℝ) ^ ℓ * (W ℓ)⁻¹) • smoothDirac^[ℓ] F x :=
  eq_inv_smul_iterate_smoothDirac_of_hasSum hm hU hFs hΩ hf hx hxU hW hr hQ ℓ

/-- **[BDeSS04c, §4.1]**, pp. 5–6: **the recurrence relation** from the monogenicity: if the CK extension on an
`x₀`-normal neighbourhood of `Ω` is near each `(0, x)` the series `∑ₗ x₀ˡ/ℓ! Q_ℓ(x)`, then `Q_{ℓ+1} = −∂Q_ℓ` on `Ω`. -/
theorem section_4_1_recurrence {m : ℕ} (hm : m ≠ 0) {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {U : Set (ℝ × EuclideanPoint m)} (hU : IsX0NormalNhd Ω U)
    {Fs : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hFs : SmoothCKMonogenicOnNhd Fs U)
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : ∀ y ∈ Ω, Fs (0, y) = F y)
    {Q : ℕ → EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hQ : ∀ x ∈ Ω, ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun ℓ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m (Q ℓ x))
        (euclideanCliffordCoordinateEquiv m (Fs (t, x)))) (ℓ : ℕ) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    Q (ℓ + 1) x = -smoothDirac (Q ℓ) x :=
  succ_eq_neg_smoothDirac_of_hasSum hm hΩ hU hFs hf hQ ℓ hx

/-- **[BDeSS04c, §4.1]**, p. 6: **the orthogonality relation**, from the Rodrigues formula and Stokes's theorem: for a
smooth weight with `|(−∂)ʲ F(x)| ≤ C (1 + |x|)^{b−j}`, `|∂ᵢ(−∂)ʲ F(x)| ≤ C (1 + |x|)^{b−j−1}`, `j < t`, and a Clifford
polynomial `R` of degree at most `d < t`, `d + b − t + m < 0`, `∫ R̄(x) (−∂)ᵗ F(x) dV(x) = 0`. -/
theorem section_4_1_orthogonality {m : ℕ} (hm : 0 < m) {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : CliffordSmooth F) {t : ℕ} {b C : ℝ}
    (hb : ∀ j < t, ∀ x, ‖euclideanCliffordCoordinateEquiv m (ckGenerated F j x)‖ ≤ C * (1 + ‖x‖) ^ (b - j))
    (hb' : ∀ j < t, ∀ i x,
      ‖euclideanCliffordCoordinateEquiv m (smoothPartial i (ckGenerated F j) x)‖ ≤ C * (1 + ‖x‖) ^ (b - j - 1))
    {d : ℕ} (hdt : d < t) (hdb : (d : ℝ) + b - t + m < 0) {R : CliffordPolynomial m}
    (hR : R ∈ cliffordPolyDegreeLE m d) :
    cliffordIntegral (fun x => cliffordConj (cliffordPolynomialRealize m R x) * ckGenerated F t x) = 0 :=
  cliffordIntegral_conj_mul_ckGenerated_eq_zero hm hF hb hb' hdt hdb hR

/-! ## §4.2.1: the associated CWT, general case (pp. 6–7) -/

/-- **[BDeSS04c, §4.2.1]**, p. 6: the orthogonality relation gives `L¹ ∩ L²`-functions `ψ = (−∂)ᵗ F` with zero
momentum, under the decay of `section_4_1_orthogonality` with `b − t + m < 0`, `t ≥ 1`. -/
theorem section_4_2_1_zero_momentum {m : ℕ} (hm : 0 < m) {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : CliffordSmooth F) {t : ℕ} {b C : ℝ}
    (hb : ∀ j < t, ∀ x, ‖euclideanCliffordCoordinateEquiv m (ckGenerated F j x)‖ ≤ C * (1 + ‖x‖) ^ (b - j))
    (hb' : ∀ j < t, ∀ i x,
      ‖euclideanCliffordCoordinateEquiv m (smoothPartial i (ckGenerated F j) x)‖ ≤ C * (1 + ‖x‖) ^ (b - j - 1))
    (ht : 0 < t) (htb : b - t + m < 0) : cliffordIntegral (ckGenerated F t) = 0 :=
  cliffordIntegral_ckGenerated_eq_zero hm hF hb hb' ht htb

/-- **[BDeSS04c, §4.2.1]**, p. 6: … and `ψ = (−∂)ᵗ F ∈ L¹ ∩ L²`, in coordinates. -/
theorem section_4_2_1_integrable {m : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : CliffordSmooth F)
    {t : ℕ} {b C : ℝ}
    (hb : ∀ x, ‖euclideanCliffordCoordinateEquiv m (ckGenerated F t x)‖ ≤ C * (1 + ‖x‖) ^ (b - t))
    (htb : b - t + m < 0) :
    Integrable (fun x => euclideanCliffordCoordinateEquiv m (ckGenerated F t x)) ∧
      MemLp (fun x => euclideanCliffordCoordinateEquiv m (ckGenerated F t x)) 2 :=
  integrable_ckGenerated hF hb htb

section Section421

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)
local notation "Vₘ" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BDeSS04c, §4.2.1]**, p. 6: `ψ^{a,b,s}(x) = a^{−m/2} s ψ(s̄ (x − b) s/a) s̄`. -/
theorem section_4_2_1_family (ψ : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) (x : Eₘ) :
    cliffordSpinWaveletFamily ψ a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (ψ (a⁻¹ • (spinSandwich s).symm (x - b))) :=
  cliffordSpinWaveletFamily_apply ψ a b s x

/-- **[BDeSS04c, (2)]**, p. 6: `F_ψ(a, b, s) = a^{m/2}/(2π)ᵐ F(s F(ψ)‾(a s̄ξs) s̄ F(f)(ξ))(−b)`. -/
theorem formula_2 (ψ f : SchwartzMap Eₘ Vₘ) {a : ℝ} (ha : 0 < a) (b : Eₘ) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s =
      ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordHat (fun ξ =>
        cliffordCoordMul (cliffordSpinConj s (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
          (cliffordHat f ξ)) (-b) :=
  (cliffordSpinWaveletTransform_eq_cliffordHat ψ f ha b s).2.2

/-- **[BDeSS04c, §4.2.1]**, p. 7: under (3) and `∫ |F(ψ)(u)|²/|u|ᵐ du < ∞`, for every constant `C`,
`[F_ψ, G_ψ] = (C (2π)ᵐ)^{−1} ∫ F(f)‾(ξ) (∫ F(ψ)(u) F(ψ)‾(u) dV(u)/|u|ᵐ) F(g)(ξ) dV(ξ)`, `m ≥ 2`. -/
theorem section_4_2_1_display (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (C : ℝ) (f g : SchwartzMap Eₘ Vₘ) :
    cliffordSpinWaveletBracket m C (cliffordSpinWaveletTransform ψ f) (cliffordSpinWaveletTransform ψ g) =
      ((C * (2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordHat f ξ) (cliffordCoordMul
        (∫ u : Eₘ, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)))
          (cliffordHat g ξ)) :=
  cliffordSpinWaveletBracket_eq_integral_inner hm hi hii C f g

/-- **[BDeSS04c, (4)]**, p. 7: under (3), `C_ψ = ∫ F(ψ)(u) F(ψ)‾(u) dV(u)/|u|ᵐ` is the real constant
`∫ |F(ψ)(u)|²/|u|ᵐ du`. -/
theorem formula_4 {ψ : Eₘ → Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1) :
    ∫ u : Eₘ, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      ((∫ u : Eₘ, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m : ℝ) : ℂ) • cliffordC m 1 :=
  integral_cliffordHat_mul_dagger_eq hi

/-- **[BDeSS04c, §4.2.1]**, p. 7: with (3) and (4) the Parseval formula `⟨f, g⟩ = [F_ψ, G_ψ]` holds, `m ≥ 2`,
`C_ψ ≠ 0`. -/
theorem section_4_2_1_parseval (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0)
    (f g : SchwartzMap Eₘ Vₘ) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
      (cliffordSpinWaveletTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_eq hm (cliffordSpinAdmissible_of_cliffordHat ψ hi hii) hC f g

/-- **[BDeSS04c, §4.2.1]**, p. 7: under (i) and (ii) the CWT is an isometry between the two `L²`-spaces. -/
theorem section_4_2_1_isometry (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (f : SchwartzMap Eₘ Vₘ) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform hm (cliffordSpinAdmissible_of_cliffordHat ψ hi hii) f

/-! ## §4.2.2: the special case of a `Spin(m)`-invariant mother wavelet (p. 7) -/

/-- **[BDeSS04c, §4.2.2]**, p. 7: for a `Spin(m)`-invariant mother wavelet, `s ψ(s̄ x s) s̄ = ψ(x)`, the family is
`ψ^{a,b}(x) = a^{−m/2} ψ((x − b)/a)`. -/
theorem section_4_2_2_family {ψ : Eₘ → Vₘ}
    (hψ : ∀ (s : Spin) x, cliffordSpinConj s (ψ ((spinSandwich s).symm x)) = ψ x) (a : ℝ) (b : Eₘ) (s : Spin) :
    cliffordSpinWaveletFamily ψ a b s = cliffordWaveletFamily ψ a b :=
  cliffordSpinWaveletFamily_eq_of_invariant hψ a b s

/-- **[BDeSS04c, §4.2.2]**, p. 7: … and the CWT is `T_ψ f(a, b) = ⟨ψ^{a,b}, f⟩`. -/
theorem section_4_2_2_transform {ψ : Eₘ → Vₘ}
    (hψ : ∀ (s : Spin) x, cliffordSpinConj s (ψ ((spinSandwich s).symm x)) = ψ x) (f : Eₘ → Vₘ) (a : ℝ) (b : Eₘ)
    (s : Spin) : cliffordSpinWaveletTransform ψ f a b s = cliffordWaveletTransform ψ f a b :=
  cliffordSpinWaveletTransform_eq_of_invariant hψ f a b s

/-- **[BDeSS04c, §4.2.2]**, p. 7: (i) `F(ψ) F(ψ)‾` real valued and radial symmetric and (ii)
`C_ψ = A_m^{−1} ∫ F(ψ) F(ψ)‾/|ξ|ᵐ dV(ξ) < ∞` make `ψ` a mother wavelet, admissible with the constant `C_ψ`. -/
theorem section_4_2_2_admissible (hm : 0 < m) (ψ : SchwartzMap Eₘ Vₘ)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hrad : ∀ u v : Eₘ, ‖u‖ = ‖v‖ → cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      cliffordCoordMul (cliffordHat ψ v) (cliffordDagger m (cliffordHat ψ v)))
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) :
    CliffordWaveletAdmissible ψ ((sphereArea m)⁻¹ * ∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) :=
  cliffordWaveletAdmissible_of_radial hm ψ hi hrad hii

/-- **[BDeSS04c, §4.2.2]**, p. 7: the Parseval formula in the invariant case, `⟨f, g⟩ = [F_ψ, G_ψ]` with
`[F, G] = C_ψ^{−1} ∫_{ℝᵐ} ∫₀^∞ F̄ G da/a^{m+1} dV(b)`, `C_ψ ≠ 0`. -/
theorem section_4_2_2_parseval (hm : 0 < m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hrad : ∀ u v : Eₘ, ‖u‖ = ‖v‖ → cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      cliffordCoordMul (cliffordHat ψ v) (cliffordDagger m (cliffordHat ψ v)))
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m)
    (hC : (sphereArea m)⁻¹ * ∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m ≠ 0) (f g : SchwartzMap Eₘ Vₘ) :
    cliffordWaveletBracket ((sphereArea m)⁻¹ * ∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m)
      (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordWaveletBracket_eq_of_radial hm hi hrad hii hC f g

end Section421

/-! ## §5.1: the Clifford–Hermite polynomials and their CWT (pp. 8–11) -/

/-- **[BDeSS04c, §5.1]**, p. 8: `H_n(x) = (−1)ⁿ e^{x²/2} dⁿ/dxⁿ e^{−x²/2}`. -/
theorem section_5_1_hermite (n : ℕ) (x : ℝ) :
    aeval x (hermite n) = (-1 : ℝ) ^ n * deriv^[n] (fun y => Real.exp (-(y ^ 2 / 2))) x * Real.exp (x ^ 2 / 2) :=
  hermite_eq_deriv_gaussian' n x

/-- **[BDeSS04c, §5.1]**, p. 8: the `H_n`, normalized, are an orthonormal basis of `L²(ℝ, e^{−x²/2})` (the standard
Gaussian measure). -/
theorem section_5_1_hermite_basis :
    ⇑hermiteGaussHilbertBasis = fun n => (√(n.factorial : ℝ))⁻¹ • hermiteGaussLp n :=
  coe_hermiteGaussHilbertBasis

/-- **[BDeSS04c, §5.1]**, p. 8: `∫ e^{−x²/2} H_n(x) H_m(x) dx = n! √(2π) δ_{n,m}`. -/
theorem section_5_1_hermite_orthogonality (n n' : ℕ) :
    ∫ x, aeval x (hermite n) * aeval x (hermite n') * Real.exp (-(x ^ 2) / 2) =
      if n = n' then √(2 * π) * n'.factorial else 0 :=
  integral_aeval_hermite_mul_aeval_hermite_mul_exp n n'

/-- **[BDeSS04c, §5.1.1]**, p. 8: the CK extension `F*` of `e^{−|x|²/2}`: monogenic on `ℝ^{m+1}`, `F*(0, x) = e^{−|x|²/2}`
and `F*(x₀, x) = e^{−|x|²/2} ∑ₗ x₀ˡ/ℓ! H_{ℓ,m}(x)`, in coordinates. -/
theorem section_5_1_1_ck {m : ℕ} (hm : 1 ≤ m) (p : ℝ × EuclideanPoint m) :
    SmoothCKMonogenicOnNhd (cliffordHermiteGenerating m) Set.univ ∧
      cliffordHermiteGenerating m (0, p.2) = Real.exp (-euclideanNormSq p.2 / 2) • 1 ∧
      HasSum (fun ℓ => (p.1 ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m
        (Real.exp (-euclideanNormSq p.2 / 2) • cliffordHermiteRadial m 0 ℓ p.2))
        (euclideanCliffordCoordinateEquiv m (cliffordHermiteGenerating m p)) :=
  ⟨smoothCKMonogenicOnNhd_cliffordHermiteGenerating hm, (cliffordHermiteGenerating_zero_fst hm p.2).1,
    hasSum_hermiteGenerating_cliffordHermiteWavelet hm p⟩

/-- **[BDeSS04c, §5.1.1]**, p. 8: the weight generates the radial Clifford–Hermite wavelets,
`(−∂)ˡ e^{−|x|²/2} = e^{−|x|²/2} H_{ℓ,m}(x)` (§4.1 for `F = e^{−|x|²/2}`). -/
theorem section_5_1_1_generated {m : ℕ} (ℓ : ℕ) :
    ckGenerated (fun y : EuclideanPoint m => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) ℓ =
      cliffordHermiteWavelet m ℓ :=
  ckGenerated_gaussian ℓ

/-- **[BDeSS04c, §5.1.1]**, p. 8: the weight `e^{−|x|²/2}` is invariant under `SO(m)`. -/
theorem section_5_1_1_radial {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanSpace ℝ (Fin m)) :
    Real.exp (-euclideanNormSq (WithLp.ofLp (spinSandwich s x)) / 2) = Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) := by
  rw [euclideanNormSq_spinSandwich]

/-- **[BDeSS04c, §5.1.1]**, p. 8: the radial Clifford–Hermite polynomials are alternatively scalar or vector valued,
`H_{ℓ,m}(x) = h(|x|²) x^{ℓ mod 2}`. -/
theorem section_5_1_1_parity {m : ℕ} (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 ℓ x = hermiteRadialProfile (m + 2 * 0) ℓ (euclideanNormSq x) •
      CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ % 2) :=
  cliffordHermiteRadial_eq_profile_smul 0 ℓ x

/-- **[BDeSS04c, §5.1.1]**, p. 8: the recurrence relation `H_{ℓ+1,m}(x) = (x − ∂) H_{ℓ,m}(x)`. -/
theorem section_5_1_1_recurrence {m : ℕ} (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 (ℓ + 1) x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordHermiteRadial m 0 ℓ x -
        smoothDirac (cliffordHermiteRadial m 0 ℓ) x :=
  cliffordHermiteRadial_succ ℓ x

/-- **[BDeSS04c, §5.1.1]**, p. 8: the Rodrigues formula `H_{ℓ,m}(x) = (−1)ˡ e^{|x|²/2} ∂ˡ e^{−|x|²/2}`. -/
theorem section_5_1_1_rodrigues {m : ℕ} (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 ℓ x = ((-1) ^ ℓ * Real.exp (euclideanNormSq x / 2)) •
      (smoothDirac^[ℓ] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues ℓ x

/-- **[BDeSS04c, §5.1.1]**, p. 8: `∫ e^{−|x|²/2} H_{ℓ,m}(x) H_{t,m}(x) dV(x) = 0`, `ℓ ≠ t`. -/
theorem section_5_1_1_orthogonality {m ℓ t : ℕ} (hm : 0 < m) (h : ℓ ≠ t) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m 0 ℓ x * cliffordHermiteRadial m 0 t x)) = 0 :=
  cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul_of_ne hm h

/-- **[BDeSS04c, §5.1.1]**, p. 8: `ψ_{t,m}(x) = e^{−|x|²/2} H_{t,m}(x) = (−1)ᵗ ∂ᵗ e^{−|x|²/2}`. -/
theorem section_5_1_1_wavelet {m : ℕ} (t : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m t x = Real.exp (-euclideanNormSq x / 2) • cliffordHermiteRadial m 0 t x ∧
      cliffordHermiteWavelet m t x = ((-1 : ℝ) ^ t) • smoothDirac^[t]
        (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x :=
  ⟨rfl, cliffordHermiteWavelet_eq_iterate_smoothDirac t x⟩

/-- **[BDeSS04c, §5.1.1]**, p. 8: for `t > 0` the wavelets have zero momentum. -/
theorem section_5_1_1_zero_momentum {m t : ℕ} (ht : 0 < t) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • cliffordHermiteRadial m 0 t x) = 0 :=
  cliffordIntegral_cliffordHermiteWavelet ht

/-- **[BDeSS04c, §5.1.1]**, p. 9: the Clifford–Hermite wavelets are alternatively scalar and vector valued. -/
theorem section_5_1_1_scalar_vector {m : ℕ} (t : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m t x =
      if Even t then (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m t (euclideanNormSq x)) • 1
      else (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m t (euclideanNormSq x)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteWavelet_radialType t x

/-- **[BDeSS04c, §5.1.1]**, p. 9: the Clifford–Hermite wavelets are `Spin(m)`-invariant, `ψ(s x s̄) = s ψ(x) s̄`. -/
theorem section_5_1_1_invariant {m : ℕ} (t : ℕ) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteWavelet m t (WithLp.ofLp (spinSandwich s x)) =
      (s : EuclideanCliffordAlgebra m) * cliffordHermiteWavelet m t (WithLp.ofLp x) *
        star (s : EuclideanCliffordAlgebra m) :=
  cliffordHermiteWavelet_spinSandwich t s x

/-- **[BDeSS04c, §5.1.1]**, p. 9: `F(ψ_{t,m})(ξ) = (2π)^{m/2} (−i)ᵗ ξᵗ e^{−|ξ|²/2}`. -/
theorem section_5_1_1_fourier {m : ℕ} (hm : 0 < m) (t : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (cliffordHermiteWaveletC m t) u =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ t *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t) :=
  cliffordHat_cliffordHermiteWaveletC hm t u

/-- **[BDeSS04c, §5.1.1]**, p. 9: `F(ψ_{t,m})(ξ) F(ψ_{t,m})‾(ξ) = (2π)ᵐ |ξ|^{2t} e^{−|ξ|²}`, radial symmetric. -/
theorem section_5_1_1_product {m : ℕ} (hm : 0 < m) (t : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletHatKernel (cliffordHermiteWaveletC m t) u =
      ((2 * π) ^ m * ‖u‖ ^ (2 * t) * Real.exp (-‖u‖ ^ 2)) • cliffordC m 1 :=
  cliffordWaveletHatKernel_cliffordHermiteWaveletC hm t u

/-- **[BDeSS04c, §5.1.1]**, p. 9: `C_{t,m} = A_m^{−1} ∫ F(ψ_{t,m}) F(ψ_{t,m})‾/|ξ|ᵐ dV(ξ) = (2π)ᵐ (t − 1)!/2`, `t ≥ 1`. -/
theorem section_5_1_1_constant {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : 1 ≤ t) :
    (sphereArea m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m), ‖cliffordHat (cliffordHermiteWaveletC m t) ξ‖ ^ 2 / ‖ξ‖ ^ m =
      (2 * π) ^ m * (t - 1).factorial / 2 :=
  inv_sphereArea_mul_integral_cliffordHat_cliffordHermiteWaveletC hm ht

/-- **[BDeSS04c, §5.1.1]**, p. 9: `C_{t,m} < +∞`: `|F(ψ_{t,m})|²/|ξ|ᵐ` is integrable, `t ≥ 1`. -/
theorem section_5_1_1_finite {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun u : EuclideanSpace ℝ (Fin m) => ‖cliffordHat (cliffordHermiteWaveletC m t) u‖ ^ 2 / ‖u‖ ^ m) :=
  ((cliffordWaveletAdmissible_cliffordHermiteWaveletC hm ht).integral_norm_sq_cliffordHat_div hm).1

/-- **[BDeSS04c, §5.1.1]**, p. 9: the vanishing moments `∫ xʲ ψ_{t,m}(x) dV(x) = 0`, `j = 0, …, t − 1`. -/
theorem section_5_1_1_moments {m t j : ℕ} (hj : j < t) :
    cliffordIntegral (fun x : EuclideanPoint m => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j *
      cliffordHermiteWavelet m t x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordHermiteWavelet hj

/-- **[BDeSS04c, §5.1.1]**, p. 9: `F_{t,m}(a, b) = a^{−m/2} ∫ e^{−|x − b|²/(2a²)} H̄_{t,m}((x − b)/a) f(x) dV(x)`. -/
theorem section_5_1_1_cwt {m : ℕ} (t : ℕ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m t) f a b =
      (a ^ (-(m : ℝ) / 2)) • ∫ x, Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
        cliffordCoordMul (cliffordC m (cliffordConj (cliffordHermiteRadial m 0 t (WithLp.ofLp (a⁻¹ • (x - b))))))
          (f x) :=
  cliffordWaveletTransform_cliffordHermiteWaveletC_eq t f a b

/-- **[BDeSS04c, §5.1.1]**, p. 9: `T_{t,m}` maps `L₂(ℝᵐ)` into `L₂(ℝ₊ × ℝᵐ, C_{t,m}^{−1} a^{−(m+1)} da dV(b))`, as the
isometry `cliffordWaveletL2` given by the integral almost everywhere, `t ≥ 1`. -/
theorem section_5_1_1_maps {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : 1 ≤ t)
    (f : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm ht) (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm ht) f
      =ᵐ[cliffordWaveletMeasure m (cliffordHermiteAdmissibility m t)]
        fun p => cliffordWaveletTransform (cliffordHermiteWaveletC m t) f p.1 p.2 :=
  cliffordWaveletL2_ae_eq hm _ _ f

/-- **[BDeSS04c, §5.1.1]**, p. 9: the Parseval formula of the Clifford–Hermite CWT, `t ≥ 1`. -/
theorem section_5_1_1_parseval {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : 1 ≤ t)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (cliffordHermiteAdmissibility m t) (cliffordWaveletTransform (cliffordHermiteWaveletC m t) f)
        (cliffordWaveletTransform (cliffordHermiteWaveletC m t) g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordWaveletBracket_eq hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm ht)
    (cliffordHermiteAdmissibility_pos hm ht).ne' f g

/-- **[BDeSS04c, §5.1.1]**, p. 9: the Clifford–Hermite CWT filters out polynomial behaviour of the signal up to
degree `t − 1`. -/
theorem section_5_1_1_filter {m t : ℕ} {q : EuclideanSpace ℝ (Fin m) → ℝ} (hq : q ∈ polyBelow m t)
    (c : CliffordCoordVec m) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m t) (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow hq c ha b

/-- **[BDeSS04c, §5.1.2]**, p. 9: for `k = 0` the radial Clifford–Hermite polynomials and wavelets are reobtained. -/
theorem section_5_1_2_radial {m : ℕ} (t : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteWavelet (CliffordPolynomial.ofClifford 1) 0 t x = cliffordHermiteWavelet m t x :=
  genCliffordHermiteWavelet_one t x

/-- **[BDeSS04c, §5.1.2]**, p. 9: the CK extension `G*` of `e^{−|x|²/2} P_k(x)`, monogenic on an `x₀`-normal
neighbourhood of `ℝᵐ`, with `G*(x₀, x) = e^{−|x|²/2} ∑ₗ H_{ℓ,m,k}(x) x₀ˡ/ℓ! P_k(x)` near each `(0, x)`. -/
theorem section_5_1_2_ck {m k : ℕ} (hm : m ≠ 0) {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ Fs : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd Fs U ∧
        (∀ x, Fs (0, x) = Real.exp (-euclideanNormSq x / 2) • cliffordPolynomialRealize m P x) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m
              (Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m k ℓ x * cliffordPolynomialRealize m P x)))
            (euclideanCliffordCoordinateEquiv m (Fs (t, x))) :=
  exists_gaussian_ckExtension hm hP hPm

/-- **[BDeSS04c, §5.1.2]**, p. 9: the weight generates the generalized polynomials,
`(−∂)ˡ(e^{−|x|²/2} P_k) = e^{−|x|²/2} H_{ℓ,m,k} P_k` (§4.1 for `F = e^{−|x|²/2} P_k`). -/
theorem section_5_1_2_generated {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) (x : EuclideanPoint m) :
    ckGenerated (fun y => gaussian y • cliffordPolynomialRealize m P y) ℓ x =
      Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m k ℓ x * cliffordPolynomialRealize m P x) :=
  ckGenerated_gaussian_smul_realize hP hPm ℓ x

/-- **[BDeSS04c, §5.1.2]**, p. 10: `H_{2ℓ+1,m,k} = (x − ∂) H_{2ℓ,m,k}`. -/
theorem section_5_1_2_odd {m : ℕ} (k ℓ : ℕ) :
    (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordHermiteRadial m k (2 * ℓ) y -
      smoothDirac (cliffordHermiteRadial m k (2 * ℓ)) y) = cliffordHermiteRadial m k (2 * ℓ + 1) :=
  ι_mul_cliffordHermiteRadial_sub_smoothDirac k ℓ

/-- **[BDeSS04c, §5.1.2]**, p. 10: `H_{2ℓ+2,m,k} = (x − ∂) H_{2ℓ+1,m,k} − 2k (x/|x|²) H_{2ℓ+1,m,k}`, `x ≠ 0`. -/
theorem section_5_1_2_even {m : ℕ} {y : EuclideanPoint m} (hy : y ≠ 0) (k ℓ : ℕ) :
    cliffordHermiteRadial m k (2 * ℓ + 2) y =
      CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordHermiteRadial m k (2 * ℓ + 1) y -
        smoothDirac (cliffordHermiteRadial m k (2 * ℓ + 1)) y -
          (2 * (k : ℝ)) • (((euclideanNormSq y)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
            cliffordHermiteRadial m k (2 * ℓ + 1) y) :=
  cliffordHermiteRadial_two_mul_add_two_eq_sub hy k ℓ

/-- **[BDeSS04c, §5.1.2]**, p. 10: the `H_{ℓ,m,k}` do not depend on the choice of `P_k`, only on `k`: one real
polynomial `h`, monic of degree `ℓ`, has `e^{|x|²/2}(−∂)ˡ(e^{−|x|²/2} P_k) = h(x) P_k(x)` for every `P_k`. -/
theorem section_5_1_2_independent {m : ℕ} (k ℓ : ℕ) :
    ∃ h : ℝ[X], h.natDegree ≤ ℓ ∧ h.coeff ℓ = 1 ∧ ∀ P : CliffordPolynomial m,
      P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P → ∀ x,
        Real.exp (euclideanNormSq x / 2) • ((fun g => -smoothDirac g)^[ℓ]
          (fun y => gaussian y • cliffordPolynomialRealize m P y)) x =
            aeval (CliffordAlgebra.ι (euclideanQuadraticForm m) x) h * cliffordPolynomialRealize m P x :=
  ⟨hermiteRadial (m + 2 * k) ℓ, natDegree_hermiteRadial_le _ ℓ, coeff_hermiteRadial_self _ ℓ,
    fun _ hP hPm x => exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize hP hPm ℓ x⟩

/-- **[BDeSS04c, §5.1.2]**, p. 10: the Rodrigues formula `H_{ℓ,m,k} P_k = e^{|x|²/2} (−∂)ˡ(e^{−|x|²/2} P_k)`. -/
theorem section_5_1_2_rodrigues {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) (x : EuclideanPoint m) :
    Real.exp (euclideanNormSq x / 2) • ((fun h => -smoothDirac h)^[ℓ]
      (fun y => gaussian y • cliffordPolynomialRealize m P y)) x =
        cliffordHermiteRadial m k ℓ x * cliffordPolynomialRealize m P x :=
  exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize hP hPm ℓ x

/-- **[BDeSS04c, §5.1.2]**, p. 10: the orthogonality relation
`∫ e^{−|x|²/2} (H_{ℓ,m,k₁} P_{k₁})‾ H_{t,m,k₂} P_{k₂} dV(x) = 0` whenever `ℓ ≠ t` or `k₁ ≠ k₂`. -/
theorem section_5_1_2_orthogonality {m k₁ k₂ : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k₁) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k₂) (hQm : PolynomialMonogenic Q) {ℓ t : ℕ} (h : ℓ ≠ t ∨ k₁ ≠ k₂) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (cliffordHermiteRadial m k₁ ℓ x * cliffordPolynomialRealize m P x) *
        (cliffordHermiteRadial m k₂ t x * cliffordPolynomialRealize m Q x))) = 0 :=
  cliffordIntegral_exp_cliffordConj_cliffordHermiteRadial_mul_eq_zero hP hPm hQ hQm h

/-- **[BDeSS04c, §5.1.2]**, p. 10: the `H_{ℓ,m,k} P_k^{(j)}` form an orthogonal basis of `L₂(ℝᵐ, e^{−|x|²/2})`:
`L² = ⨁̂_{ℓ,k} H_ℓ(M⁺(k))`, `m ≥ 1`, the class of `H_ℓ(P)` being `x ↦ H_{ℓ,m,k}(x) P(x)`. -/
theorem section_5_1_2_basis {m : ℕ} (hm : 0 < m) :
    IsHilbertSum ℝ (fun i => cliffordHermiteL2 m i) (fun i => (cliffordHermiteL2 m i).subtypeₗᵢ) ∧
      ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
        ∀ ℓ : ℕ, cliffordGaussianL2Realize m (cliffordHermite ℓ P) =ᵐ[gaussianMeasure m]
          fun x => cliffordEuclideanCoords m (cliffordHermiteRadial m k ℓ x * cliffordPolynomialRealize m P x) :=
  ⟨cliffordHermiteL2_isHilbertSum hm, fun _ _ hP hPm ℓ => cliffordGaussianL2Realize_cliffordHermite_ae_eq hP hPm ℓ⟩

/-- **[BDeSS04c, §5.1.2]**, p. 10: `ψ_{t,m,k} = e^{−|x|²/2} H_{t,m,k} P_k = (−1)ᵗ ∂ᵗ(e^{−|x|²/2} P_k)`. -/
theorem section_5_1_2_wavelet {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (t : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteWavelet P k t x =
        Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m k t x * cliffordPolynomialRealize m P x) ∧
      genCliffordHermiteWavelet P k t x = ((-1 : ℝ) ^ t) • smoothDirac^[t]
        (fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize m P y) x :=
  ⟨rfl, genCliffordHermiteWavelet_eq_iterate_smoothDirac hP hPm t x⟩

/-- **[BDeSS04c, §5.1.2]**, p. 10: for `(t, k) ≠ (0, 0)` the `ψ_{t,m,k}` have zero momentum. -/
theorem section_5_1_2_zero_momentum {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) {t : ℕ} (h : t ≠ 0 ∨ k ≠ 0) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordHermiteRadial m k t x * cliffordPolynomialRealize m P x)) = 0 :=
  cliffordIntegral_exp_cliffordHermiteRadial_mul_eq_zero hP hPm h

/-- **[BDeSS04c, §5.1.2]**, p. 10: `ψ_{t,m,k} ∈ L¹ ∩ L²`. -/
theorem section_5_1_2_integrable {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (t : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => cliffordC m (genCliffordHermiteWavelet P k t (WithLp.ofLp x))) ∧
      MemLp (fun x : EuclideanSpace ℝ (Fin m) => cliffordC m (genCliffordHermiteWavelet P k t (WithLp.ofLp x))) 2 :=
  integrable_genCliffordHermiteWavelet hP hPm t

/-- **[BDeSS04c, §5.1.2]**, p. 10: `F(ψ_{t,m,k})(ξ) = 2^{m/2−1} π^{1/2} (−i)^{t+k} A_{m−1} Γ((m − 1)/2) ξᵗ P_k(ξ)
e^{−|ξ|²/2}`, `A_{m−1}` the area of `S^{m−2}`, `m ≥ 2`. -/
theorem section_5_1_2_fourier {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m) (t : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (genCliffordHermiteWaveletSchwartz m P k t) u =
      (((2 ^ ((m : ℝ) / 2 - 1) * √π * sphereArea (m - 1) * Real.Gamma (((m : ℝ) - 1) / 2) : ℝ) : ℂ) *
          (-Complex.I) ^ (t + k) * (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t *
          cliffordPolynomialRealize m P (WithLp.ofLp u)) :=
  cliffordHat_genCliffordHermiteWaveletSchwartz_eq_sphereArea hP hPm hm t u

/-- **[BDeSS04c, §5.1.2]**, p. 10: the GCHCWT `T_{t,m,k} f(a, b, s) =
a^{−m/2} ∫ s e^{−|x − b|²/(2a²)} P̄_k(y) H̄_{t,m,k}(y) s̄ f(x) dV(x)`, `y = s̄ (x − b) s/a`. -/
theorem section_5_1_2_cwt {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (t : ℕ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (genCliffordHermiteWaveletSchwartz m P k t) f a b s = (a ^ (-(m : ℝ) / 2)) •
      ∫ x, cliffordCoordMul (cliffordSpinConj s (cliffordC m (Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
        (cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))) *
          cliffordConj (cliffordHermiteRadial m k t (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))))))) (f x) :=
  cliffordSpinWaveletTransform_genCliffordHermiteWaveletSchwartz hP hPm t f a b s

/-- **[BDeSS04c, §5.1.2]**, p. 11: on condition that `F(ψ_{t,m,k}) F(ψ_{t,m,k})‾` is real valued and `C_{t,m,k} < ∞`,
the GCHCWT maps `L₂(ℝᵐ)` isometrically into `L₂(ℝ₊ × ℝᵐ × Spin(m), C_{t,m,k}^{−1} a^{−(m+1)} da dV(b) ds)`, `m ≥ 2`. -/
theorem section_5_1_2_isometry {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m} {t : ℕ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat (genCliffordHermiteWaveletSchwartz m P k t) u)
      (cliffordDagger m (cliffordHat (genCliffordHermiteWaveletSchwartz m P k t) u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : EuclideanSpace ℝ (Fin m) =>
      ‖cliffordHat (genCliffordHermiteWaveletSchwartz m P k t) u‖ ^ 2 / ‖u‖ ^ m)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (genCliffordHermiteWaveletSchwartz m P k t) f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m (genCliffordHermiteWaveletSchwartz m P k t) * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform hm (cliffordSpinAdmissible_of_cliffordHat _ hi hii) f

/-- **[BDeSS04c, §5.1.2]**, p. 11: `F(ψ_{t,m,k}) F(ψ_{t,m,k})‾ = 2^{m−2} π [A_{m−1} Γ((m − 1)/2)]² e^{−|ξ|²}
ξᵗ P_k(ξ) P̄_k(ξ) (−ξ)ᵗ`, `m ≥ 2`. -/
theorem section_5_1_2_product {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m) (t : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordCoordMul (cliffordHat (genCliffordHermiteWaveletSchwartz m P k t) u)
        (cliffordDagger m (cliffordHat (genCliffordHermiteWaveletSchwartz m P k t) u)) =
      ((2 ^ (m - 2) * π * (sphereArea (m - 1) * Real.Gamma (((m : ℝ) - 1) / 2)) ^ 2 *
          Real.exp (-euclideanNormSq (WithLp.ofLp u)) : ℝ) : ℂ) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t *
          (cliffordPolynomialRealize m P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp u))) *
            (-CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u)) ^ t) :=
  cliffordHat_mul_dagger_genCliffordHermiteWaveletSchwartz hP hPm hm t u

/-- **[BDeSS04c, §5.1.2]**, p. 11: `F(ψ_{t,m,k}) F(ψ_{t,m,k})‾` is real valued iff `P_k P̄_k` is, `m ≥ 2`. -/
theorem section_5_1_2_real_iff {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m) (t : ℕ) :
    (∀ u : EuclideanSpace ℝ (Fin m), ∃ r : ℝ, cliffordCoordMul (cliffordHat (genCliffordHermiteWaveletSchwartz m P k t) u)
        (cliffordDagger m (cliffordHat (genCliffordHermiteWaveletSchwartz m P k t) u)) = (r : ℂ) • cliffordC m 1) ↔
      ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1 :=
  cliffordHat_mul_dagger_genCliffordHermiteWaveletSchwartz_iff hP hPm hm t

/-- **[BDeSS04c, §5.1.2]**, p. 11: if `P_k P̄_k` is real valued, the generalized Clifford–Hermite wavelets,
`(t, k) ≠ (0, 0)`, satisfy the admissibility condition, `m ≥ 2`. -/
theorem section_5_1_2_admissible {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m)
    (hreal : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {t : ℕ} (h : t ≠ 0 ∨ k ≠ 0) : CliffordSpinAdmissible (genCliffordHermiteWaveletSchwartz m P k t) :=
  cliffordSpinAdmissible_genCliffordHermiteWaveletSchwartz hP hPm hm hreal h

/-! ## §5.2: the Clifford–Gegenbauer polynomials and their CWT (pp. 11–14) -/

/-- **[BDeSS04c, §5.2]**, p. 11: the Rodrigues formula of the Gegenbauer polynomials,
`C_n^λ(x) = (−1)ⁿ Γ(λ + 1/2) Γ(n + 2λ)/(2ⁿ n! Γ(2λ) Γ(n + λ + 1/2)) (1 − x²)^{1/2−λ} dⁿ/dxⁿ (1 − x²)^{n+λ−1/2}`
on `]−1, 1[`, `λ > −1/2`, `λ ≠ 0`. -/
theorem section_5_2_gegenbauer_rodrigues {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) :
    (gegenbauerPolynomial μ n).eval t =
      (-1) ^ n * Real.Gamma (μ + 1 / 2) * Real.Gamma (n + 2 * μ) /
          (2 ^ n * n.factorial * Real.Gamma (2 * μ) * Real.Gamma (n + μ + 1 / 2)) *
        (1 - t ^ 2) ^ (1 / 2 - μ) * iteratedDeriv n (fun s : ℝ => (1 - s ^ 2) ^ ((n : ℝ) + μ - 1 / 2)) t :=
  gegenbauerPolynomial_eq_rodrigues_gamma hμ hμ0 n ht

/-- **[BDeSS04c, §5.2]**, p. 11: the Gegenbauer polynomials, normalized, are an orthonormal basis of
`L²(]−1, 1[, (1 − x²)^{λ−1/2})`, `λ > −1/2`, `λ ≠ 0`. -/
theorem section_5_2_gegenbauer_basis {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (gegenbauerMeasure μ)), ⇑b = gegenbauerLpNormalized hμ :=
  ⟨gegenbauerHilbertBasis hμ hμ0, coe_gegenbauerHilbertBasis hμ hμ0⟩

/-- **[BDeSS04c, §5.2]**, p. 11: `∫_{−1}^1 C_n^λ C_k^λ (1 − x²)^{λ−1/2} dx = π 2^{1−2λ} Γ(n + 2λ)/(n! (λ + n) Γ(λ)²) δ_{n,k}`,
`λ > −1/2`, `λ ≠ 0`. -/
theorem section_5_2_gegenbauer_orthogonality {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) (n k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (gegenbauerPolynomial μ n).eval t * (gegenbauerPolynomial μ k).eval t * (1 - t ^ 2) ^ (μ - 1 / 2) =
      if n = k then π * 2 ^ (1 - 2 * μ) * Real.Gamma (n + 2 * μ) / (n.factorial * (μ + n) * Real.Gamma μ ^ 2) else 0 :=
  integral_gegenbauerPolynomial_mul_eq_ite hμ hμ0 n k

/-- **[BDeSS04c, §5.2]**, p. 11: the Gegenbauer polynomials are a special case of the Jacobi polynomials,
`C_n^λ = (2λ)_n/(λ + 1/2)_n P_n^{(λ−1/2, λ−1/2)}`, `λ > −1/2`. -/
theorem section_5_2_jacobi {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    gegenbauerPolynomial μ n =
      C ((ascPochhammer ℝ n).eval (2 * μ) / (ascPochhammer ℝ n).eval (μ + 1 / 2)) * jacobiP n (μ - 1 / 2) (μ - 1 / 2) :=
  gegenbauerPolynomial_eq_jacobiP_of_lt hμ n

/-- **[BDeSS04c, §5.2.1]**, p. 11: the CK extension `F*` of `(1 + |x|²)^α`, monogenic on an `x₀`-normal
neighbourhood of `ℝᵐ`, with `F*(x₀, x) = ∑ₗ x₀ˡ/ℓ! G_{ℓ,m,α}(x) (1 + |x|²)^{α−ℓ}` near each `(0, x)`. -/
theorem section_5_2_1_ck {m : ℕ} (hm : m ≠ 0) (α : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = gegenbauerWeight α x • cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m
              (gegenbauerWeight (α - ℓ) x • (cliffordGegenbauerVec m 0 α ℓ x *
                cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x)))
            (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  exists_gegenbauer_ckExtension hm ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one α

/-- **[BDeSS04c, §5.2]**, pp. 11, 13: the weights `(1 + |x|²)^α P_k` generate the (generalized) Clifford–Gegenbauer
polynomials, `(−∂)ˡ((1 + |x|²)^α P_k) = (1 + |x|²)^{α−ℓ} G_{ℓ,m,k,α} P_k` (§4.1; `k = 0`, `P = 1` the radial ones). -/
theorem section_5_2_generated {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    ckGenerated (fun y => gegenbauerWeight α y • cliffordPolynomialRealize m P y) ℓ x =
      gegenbauerWeight (α - ℓ) x • (cliffordGegenbauerVec m k α ℓ x * cliffordPolynomialRealize m P x) :=
  ckGenerated_gegenbauerWeight_smul_realize hP hPm α ℓ x

/-- **[BDeSS04c, §5.2.1]**, p. 12: "`G_{ℓ,m,α}` is a polynomial of degree `ℓ`", read as degree at most `ℓ`, with the
top coefficient `∏_{i<ℓ} −(2(α − i) + B_i)`. -/
theorem section_5_2_1_degree (μ α : ℝ) (ℓ : ℕ) :
    (gegenbauerVector μ α ℓ).natDegree ≤ ℓ ∧
      (gegenbauerVector μ α ℓ).coeff ℓ = ∏ i ∈ Finset.range ℓ, -(2 * (α - i) + vectorDiracConstant μ i) :=
  ⟨natDegree_gegenbauerVector_le μ α ℓ, coeff_gegenbauerVector_self μ α ℓ⟩

/-- **[BDeSS04c, §5.2.1]**, p. 12: `G_{2ℓ,m,α}` contains only even and `G_{2ℓ+1,m,α}` only odd powers of `x`. -/
theorem section_5_2_1_parity (μ α : ℝ) {ℓ j : ℕ} (h : Odd (j + ℓ)) : (gegenbauerVector μ α ℓ).coeff j = 0 :=
  coeff_gegenbauerVector_parity μ α h

/-- **[BDeSS04c, §5.2.1]**, p. 12: `G_{ℓ+1,m,α}(x) = −2(α − ℓ) G_{ℓ,m,α}(x) x − (1 + |x|²) ∂G_{ℓ,m,α}(x)`. -/
theorem section_5_2_1_recurrence {m : ℕ} (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m 0 α (ℓ + 1) x =
      -(2 * (α - ℓ)) • (cliffordGegenbauerVec m 0 α ℓ x * CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
        (1 + euclideanNormSq x) • smoothDirac (cliffordGegenbauerVec m 0 α ℓ) x :=
  cliffordGegenbauerVec_succ α ℓ x

/-- **[BDeSS04c, §5.2.1]**, p. 12: `G_{ℓ,m,α}(x) = (−1)ˡ (1 + |x|²)^{ℓ−α} ∂ˡ (1 + |x|²)^α`. -/
theorem section_5_2_1_rodrigues {m : ℕ} (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m 0 α ℓ x * cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x =
      ((-1) ^ ℓ * gegenbauerWeight (ℓ - α) x) • smoothDirac^[ℓ]
        (fun y => gegenbauerWeight α y • cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y) x :=
  cliffordGegenbauerVec_mul_eq_rodrigues ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one α ℓ x

/-- **[BDeSS04c, §5.2.1]**, p. 12: `∫ Ḡ_{ℓ,m,α+ℓ}(x) G_{t,m,α+t}(x) (1 + |x|²)^α dV(x) = 0` for `ℓ < t` and
`2t < −2α − m + 1`. -/
theorem section_5_2_1_orthogonality {m : ℕ} (hm : 0 < m) {ℓ t : ℕ} (hℓt : ℓ < t) {α : ℝ}
    (hα : 2 * (t : ℝ) < -2 * α - m + 1) :
    cliffordIntegral (fun x => gegenbauerWeight α x • (cliffordConj (cliffordGegenbauerVec m 0 (α + ℓ) ℓ x) *
      cliffordGegenbauerVec m 0 (α + t) t x)) = 0 :=
  cliffordIntegral_gegenbauerRadial_orthogonal hm hℓt hα

/-- **[BDeSS04c, §5.2.1]**, p. 12: `ψ_{t,m,α}(x) = G_{t,m,α+t}(x)(1 + |x|²)^α = (−1)ᵗ ∂ᵗ (1 + |x|²)^{α+t}`. -/
theorem section_5_2_1_wavelet {m : ℕ} (t : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α x =
      (-1 : ℝ) ^ t • smoothDirac^[t] (fun y => gegenbauerWeight (α + t) y •
        cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y) x :=
  cliffordGegenbauerWavelet_eq ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one t α x

/-- **[BDeSS04c, §5.2.1]**, p. 12: the Clifford–Gegenbauer wavelets are alternatively scalar or vector valued. -/
theorem section_5_2_1_scalar_vector {m : ℕ} (t : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α x =
      c • (if Even t then 1 else CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  cliffordGegenbauerWavelet_radial_parity t α x

/-- **[BDeSS04c, §5.2.1]**, p. 12: the wavelets are `L¹ ∩ L²`-functions for `0 < t < (−2α − m + 1)/2`. -/
theorem section_5_2_1_integrable {m t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    Integrable (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) ∧
      MemLp (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) 2 :=
  integrable_cliffordGegenbauerWaveletC ofClifford_one_mem_homogeneousCliffordSubmodule (by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast; linarith)

/-- **[BDeSS04c, §5.2.1]**, p. 12: zero momentum for `0 < t < (−2α − m + 1)/2`. -/
theorem section_5_2_1_zero_momentum {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    cliffordIntegral (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α) = 0 :=
  cliffordIntegral_cliffordGegenbauerWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht (by simpa using htα)

/-- **[BDeSS04c, §5.2.1]**, p. 12: `0 < t < (−2α − m + 1)/2` forces `α < 0`. -/
theorem section_5_2_1_alpha_neg {m t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - m + 1) / 2) : α < 0 := by
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- **[BDeSS04c, §5.2.1]**, p. 12: the wavelets are `Spin(m)`-invariant, `s ψ_{t,m,α}(s̄ x s) s̄ = ψ_{t,m,α}(x)`. -/
theorem section_5_2_1_invariant {m : ℕ} (t : ℕ) (α : ℝ) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinRotate s (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) =
      cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α) :=
  cliffordSpinRotate_cliffordGegenbauerWavelet_radial t α s

/-- **[BDeSS04c, §5.2.1]**, p. 12: the vanishing moments `∫ xʲ ψ_{t,m,α}(x) dV(x) = 0` for `0 ≤ j < −m − t − 2α` and
`j < t`. -/
theorem section_5_2_1_moments {m : ℕ} (hm : 0 < m) {j t : ℕ} (hjt : j < t) {α : ℝ}
    (hj : (j : ℝ) < -m - t - 2 * α) :
    cliffordIntegral (fun x => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j *
      cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one hjt (by simpa using hj)

/-- **[BDeSS04c, §5.2.1]**, p. 12: `F(ψ_{t,m,α})(ξ) = (−i)ᵗ (2π)^{m/2} 2^{α+t+1}/Γ(−α − t) |ξ|^{−m/2−α−t} K_{m/2+α+t}(|ξ|) ξᵗ`,
`0 < t < (−2α − m + 1)/2`, `ξ ≠ 0`. -/
theorem section_5_2_1_fourier {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u =
      ((-Complex.I) ^ t * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (α + t + 1) / Gamma (-α - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - α - t) * macdonaldK (m / 2 + α + t) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t) :=
  cliffordHat_cliffordGegenbauerWavelet_radial hm ht htα hu

/-- **[BDeSS04c, §5.2.1]**, p. 12: `F(ψ_{t,m,α}) F(ψ_{t,m,α})‾` is radial symmetric. -/
theorem section_5_2_1_radial {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) {u v : EuclideanSpace ℝ (Fin m)} (huv : ‖u‖ = ‖v‖) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun
          (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)) =
      cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) v)
        (cliffordDagger m (cliffordHat (cliffordCFun
          (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) v)) :=
  cliffordHat_mul_dagger_cliffordGegenbauerWavelet_radial hm ht htα huv

/-- **[BDeSS04c, §5.2.1]**, p. 13: `C_{t,m,α} = A_m^{−1} ∫ F(ψ_{t,m,α})(ξ) F(ψ_{t,m,α})‾(ξ)/|ξ|ᵐ dV(ξ)`. -/
theorem section_5_2_1_constant {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    (gegenbauerRadialAdmissibility m t α : ℂ) • cliffordC m 1 = ((sphereArea m)⁻¹ : ℝ) •
      ∫ u : EuclideanSpace ℝ (Fin m), (‖u‖ ^ m)⁻¹ • cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)
        (cliffordDagger m
          (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)) :=
  gegenbauerRadialAdmissibility_eq_integral hm ht htα

/-- **[BDeSS04c, §5.2.1]**, p. 13: `C_{t,m,α} = (2π)ᵐ 2^{2α+2t+2}/(A_m Γ(−α − t)²)
∫ |ξ|^{−m−2α} |K_{m/2+α+t}(|ξ|)|²/|ξ|ᵐ dV(ξ)`. -/
theorem section_5_2_1_constant_norm {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    gegenbauerRadialAdmissibility m t α = (2 * π) ^ m * 2 ^ (2 * α + 2 * t + 2) / (sphereArea m * Gamma (-α - t) ^ 2) *
      ∫ u : EuclideanSpace ℝ (Fin m), ‖u‖ ^ (-(m : ℝ) - 2 * α) * macdonaldK (m / 2 + α + t) ‖u‖ ^ 2 / ‖u‖ ^ m :=
  gegenbauerRadialAdmissibility_eq_integral_norm hm ht htα

/-- **[BDeSS04c, §5.2.1]**, p. 13: the admissibility constant is finite, `0 < t < (−2α − m + 1)/2`. -/
theorem section_5_2_1_finite {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    Integrable fun u : EuclideanSpace ℝ (Fin m) =>
      ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u‖ ^ 2 /
        ‖u‖ ^ m :=
  integrable_norm_sq_cliffordHat_cliffordGegenbauerWavelet_div hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht (by simpa using htα)

/-- **[BDeSS04c, §5.2.1]**, p. 13: the Clifford–Gegenbauer CWT is an isometry: the Parseval formula
`[F_{t,m,α}, G_{t,m,α}] = ⟨f, g⟩`, Schwartz signals. -/
theorem section_5_2_1_parseval {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (gegenbauerRadialAdmissibility m t α) (gegenbauerRadialCWT m t α f)
      (gegenbauerRadialCWT m t α g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordWaveletBracket_gegenbauerRadialCWT hm ht htα f g

/-- **[BDeSS04c, §5.2.2]**, p. 13: the CK extension `G*` of `(1 + |x|²)^α P_k(x)`,
`G*(x₀, x) = ∑ₗ x₀ˡ/ℓ! G_{ℓ,m,k,α}(x) (1 + |x|²)^{α−ℓ} P_k(x)`, near each `(0, x)`. -/
theorem section_5_2_2_ck {m k : ℕ} (hm : m ≠ 0) {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = gegenbauerWeight α x • cliffordPolynomialRealize m P x) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m
              (gegenbauerWeight (α - ℓ) x • (cliffordGegenbauerVec m k α ℓ x * cliffordPolynomialRealize m P x)))
            (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  exists_gegenbauer_ckExtension hm hP hPm α

/-- **[BDeSS04c, §5.2.2]**, p. 13: the generalized Clifford–Gegenbauer polynomials do not depend on the choice of
`P_k`: one real polynomial `g` has `G_{ℓ,m,k,α} P_k = g(x) P_k` for every `P_k`. -/
theorem section_5_2_2_independent {m : ℕ} (k : ℕ) (α : ℝ) (ℓ : ℕ) :
    ∃ g : ℝ[X], ∀ M : CliffordPolynomial m, M ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic M →
      ∀ x, ((-1) ^ ℓ * gegenbauerWeight (ℓ - α) x) •
        smoothDirac^[ℓ] (fun y => gegenbauerWeight α y • cliffordPolynomialRealize m M y) x =
          Polynomial.aeval (CliffordAlgebra.ι (euclideanQuadraticForm m) x) g * cliffordPolynomialRealize m M x :=
  exists_gegenbauer_independent k α ℓ

/-- **[BDeSS04c, §5.2.2]**, p. 13: the Rodrigues formula
`G_{ℓ,m,k,α}(x) P_k(x) = (−1)ˡ (1 + |x|²)^{ℓ−α} ∂ˡ((1 + |x|²)^α P_k(x))`. -/
theorem section_5_2_2_rodrigues {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m k α ℓ x * cliffordPolynomialRealize m P x =
      ((-1) ^ ℓ * gegenbauerWeight (ℓ - α) x) •
        smoothDirac^[ℓ] (fun y => gegenbauerWeight α y • cliffordPolynomialRealize m P y) x :=
  cliffordGegenbauerVec_mul_eq_rodrigues hP hPm α ℓ x

/-- **[BDeSS04c, §5.2.2]**, p. 13:
`G_{2ℓ+1,m,k,α}(x) = −2(α − 2ℓ) x G_{2ℓ,m,k,α}(x) − (1 + |x|²) ∂G_{2ℓ,m,k,α}(x)`. -/
theorem section_5_2_2_recurrence_odd {m : ℕ} (k : ℕ) (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m k α (2 * ℓ + 1) x =
      -(2 * (α - (2 * ℓ : ℕ))) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordGegenbauerVec m k α (2 * ℓ) x) -
        (1 + euclideanNormSq x) • smoothDirac (cliffordGegenbauerVec m k α (2 * ℓ)) x :=
  cliffordGegenbauerVec_two_mul_add_one k α ℓ x

/-- **[BDeSS04c, §5.2.2]**, p. 13: `G_{2ℓ+2,m,k,α}(x) = −2(α − 2ℓ − 1) x G_{2ℓ+1,m,k,α}(x)
− (1 + |x|²)(2k x/|x|² G_{2ℓ+1,m,k,α}(x) + ∂G_{2ℓ+1,m,k,α}(x))`, `x ≠ 0`. -/
theorem section_5_2_2_recurrence_even {m : ℕ} (k : ℕ) (α : ℝ) (ℓ : ℕ) {x : EuclideanPoint m}
    (hx : euclideanNormSq x ≠ 0) :
    cliffordGegenbauerVec m k α (2 * ℓ + 2) x =
      -(2 * (α - (2 * ℓ + 1 : ℕ))) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          cliffordGegenbauerVec m k α (2 * ℓ + 1) x) -
        (1 + euclideanNormSq x) • ((2 * (k : ℝ)) • (((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
          cliffordGegenbauerVec m k α (2 * ℓ + 1) x) +
            smoothDirac (cliffordGegenbauerVec m k α (2 * ℓ + 1)) x) :=
  cliffordGegenbauerVec_two_mul_add_two k α ℓ hx

/-- **[BDeSS04c, §5.2.2]**, p. 13: for `ℓ < t` and `2t < −2α − m + 1 − k₁ − k₂`,
`∫ (1 + |x|²)^α P̄_{k₁}(x) Ḡ_{ℓ,m,k₁,α+ℓ}(x) G_{t,m,k₂,α+t}(x) P_{k₂}(x) dV(x) = 0`. -/
theorem section_5_2_2_orthogonality {m k₁ k₂ : ℕ} (hm : 0 < m) {P₁ P₂ : CliffordPolynomial m}
    (hP₁ : P₁ ∈ homogeneousCliffordSubmodule m k₁) (hP₁m : PolynomialMonogenic P₁)
    (hP₂ : P₂ ∈ homogeneousCliffordSubmodule m k₂) (hP₂m : PolynomialMonogenic P₂) {ℓ t : ℕ} (hℓt : ℓ < t)
    {α : ℝ} (hα : 2 * (t : ℝ) < -2 * α - m + 1 - k₁ - k₂) :
    cliffordIntegral (fun x => gegenbauerWeight α x • (cliffordConj (cliffordPolynomialRealize m P₁ x) *
      cliffordConj (cliffordGegenbauerVec m k₁ (α + ℓ) ℓ x) *
        (cliffordGegenbauerVec m k₂ (α + t) t x * cliffordPolynomialRealize m P₂ x))) = 0 :=
  cliffordIntegral_gegenbauer_orthogonal hm hP₁ hP₁m hP₂ hP₂m hℓt hα

/-- **[BDeSS04c, §5.2.2]**, p. 14: `ψ_{t,m,k,α} = (1 + |x|²)^α G_{t,m,k,α+t} P_k = (−1)ᵗ ∂ᵗ((1 + |x|²)^{α+t} P_k)`. -/
theorem section_5_2_2_wavelet {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (t : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    cliffordGegenbauerWavelet m P k t α x =
      (-1 : ℝ) ^ t • smoothDirac^[t] (fun y => gegenbauerWeight (α + t) y • cliffordPolynomialRealize m P y) x :=
  cliffordGegenbauerWavelet_eq hP hPm t α x

/-- **[BDeSS04c, §5.2.2]**, p. 14: the wavelets are generated functions, `ψ_{t,m,k,α} = (−∂)ᵗ((1 + |x|²)^{α+t} P_k)`. -/
theorem section_5_2_2_generated {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (t : ℕ) (α : ℝ) :
    cliffordGegenbauerWavelet m P k t α =
      ckGenerated (fun y => gegenbauerWeight (α + t) y • cliffordPolynomialRealize m P y) t :=
  cliffordGegenbauerWavelet_eq_ckGenerated hP hPm t α

/-- **[BDeSS04c, §5.2.2]**, p. 14: for `0 < t < (−2α − m + 1 − k)/2` the wavelets are `L¹ ∩ L²`-functions. -/
theorem section_5_2_2_integrable {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    {t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    Integrable (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) ∧
      MemLp (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) 2 :=
  integrable_cliffordGegenbauerWaveletC hP (by have : (1 : ℝ) ≤ t := (by exact_mod_cast ht); linarith)

/-- **[BDeSS04c, §5.2.2]**, p. 14: … with zero momentum. -/
theorem section_5_2_2_zero_momentum {m k : ℕ} (hm : 0 < m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    cliffordIntegral (cliffordGegenbauerWavelet m P k t α) = 0 :=
  cliffordIntegral_cliffordGegenbauerWavelet hm hP hPm ht htα

/-- **[BDeSS04c, §5.2.2]**, p. 14: `F(ψ_{t,m,k,α})(ξ) = (−i)^{t+k} √π 2^{α+t+m/2} Γ((m − 1)/2) A_{m−1}/Γ(−α − t)
ξᵗ P_k(ξ) |ξ|^{−m/2−α−t−k} K_{m/2+α+t+k}(|ξ|)`, `A_{m−1}` the area of `S^{m−2}`, `ξ ≠ 0`. -/
theorem section_5_2_2_fourier {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u =
      ((-Complex.I) ^ (t + k) * ((√π * 2 ^ (α + t + (m : ℝ) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) * sphereArea (m - 1) /
        Real.Gamma (-α - t) * ‖u‖ ^ (-(m : ℝ) / 2 - α - t - k) * macdonaldK (m / 2 + α + t + k) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t *
          cliffordPolynomialRealize m P (WithLp.ofLp u)) :=
  cliffordHat_cliffordGegenbauerWavelet_eq_sphereArea hm hP hPm ht htα hu

/-- **[BDeSS04c, §5.2.2]**, p. 14: the vanishing moments `∫ xʲ ψ_{t,m,k,α}(x) dV(x) = 0` for
`0 ≤ j < −m − t − 2α − k` and `j < t`. -/
theorem section_5_2_2_moments {m k : ℕ} (hm : 0 < m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {j t : ℕ} (hjt : j < t) {α : ℝ}
    (hj : (j : ℝ) < -m - t - 2 * α - k) :
    cliffordIntegral (fun x => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j * cliffordGegenbauerWavelet m P k t α x) =
      0 :=
  cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet hm hP hPm hjt hj

/-- **[BDeSS04c, §5.2.2]**, p. 14: the GCGCWT, `T_{t,m,k,α} f(a, b, s) = a^{−m/2} ∫ s P̄_k(y) Ḡ_{t,m,k,α+t}(y)
(1 + |x − b|²/a²)^α s̄ f(x) dV(x)`, `y = s̄ (x − b) s/a`. -/
theorem section_5_2_2_cwt {m : ℕ} (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (s : spinGroup (euclideanQuadraticForm m)) :
    gegenbauerCWT m P k t α f a b s = (a ^ (-(m : ℝ) / 2)) • ∫ x, cliffordCoordMul (cliffordSpinConj s (cliffordC m
      ((1 + ‖x - b‖ ^ 2 / a ^ 2) ^ α •
        (cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))) *
          cliffordConj (cliffordGegenbauerVec m k (α + t) t (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))))))) (f x) :=
  gegenbauerCWT_eq_explicit P k t α f a b s

/-- **[BDeSS04c, §5.2.2]**, p. 14: the GCGCWT is an isometry if `F(ψ) F(ψ)‾` is real valued and `C_{t,m,k,α} < ∞`,
`0 < t < (−2α − m + 1 − k)/2`, `m ≥ 2`. -/
theorem section_5_2_2_isometry {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)
      (cliffordDagger m (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : EuclideanSpace ℝ (Fin m) =>
      ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u‖ ^ 2 / ‖u‖ ^ m)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖gegenbauerCWT m P k t α f a b s‖ ^ 2))
        ∂spinHaar m =
      ENNReal.ofReal (cliffordHatAdmissibility m (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) *
        ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform_of_integrable hm
    ⟨(integrable_cliffordGegenbauerWaveletC hP (by have : (1 : ℝ) ≤ t := (by exact_mod_cast ht); linarith)).1, hi, hii⟩ f

/-- **[BDeSS04c, §5.2.2]**, p. 14: `F(ψ_{t,m,k,α}) F(ψ_{t,m,k,α})‾` is real valued at `ξ ≠ 0` iff `P_k(ξ) P̄_k(ξ)` is. -/
theorem section_5_2_2_real_iff {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    (∃ r : ℝ, cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)) =
          (r : ℂ) • cliffordC m 1) ↔
      ∃ r : ℝ, cliffordPolynomialRealize m P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp u)) =
        r • 1 :=
  exists_cliffordHat_mul_dagger_iff hm hP hPm ht htα hu

/-- **[BDeSS04c, §5.2.2]**, p. 14: `C_{t,m,k,α}` is finite for `0 < t < (−2α − m + 1 − k)/2`. -/
theorem section_5_2_2_finite {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    Integrable fun u : EuclideanSpace ℝ (Fin m) =>
      ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u‖ ^ 2 / ‖u‖ ^ m :=
  integrable_norm_sq_cliffordHat_cliffordGegenbauerWavelet_div hm hP hPm ht htα

/-! ## §5.3: the Clifford–Laguerre polynomials and their CWT (pp. 15–16) -/

/-- **[BDeSS04c, §5.3]**, p. 15: `L_n^{(α)}(x) = x^{−α} eˣ/n! dⁿ/dxⁿ(e^{−x} x^{n+α})`, `x > 0`. -/
theorem section_5_3_laguerre_rodrigues (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (generalizedLaguerre α n).eval x =
      x ^ (-α) * Real.exp x / n.factorial * iteratedDeriv n (fun t => Real.exp (-t) * t ^ ((n : ℝ) + α)) x :=
  generalizedLaguerre_eq_rodrigues α n hx

/-- **[BDeSS04c, §5.3]**, p. 15: the generalized Laguerre polynomials, normalized, are an orthonormal basis of
`L²([0, ∞[, x^α e^{−x})`, `α > −1`. -/
theorem section_5_3_laguerre_basis {α : ℝ} (hα : -1 < α) :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (laguerreMeasure α)), ⇑b = normalizedLaguerreLp hα :=
  ⟨laguerreHilbertBasis hα, coe_laguerreHilbertBasis hα⟩

/-- **[BDeSS04c, §5.3]**, p. 15: `∫₀^∞ L_m^{(α)} L_n^{(α)} x^α e^{−x} dx = Γ(1 + α) C(n + α, n) δ_{m,n}`, `α > −1`. -/
theorem section_5_3_laguerre_orthogonality {α : ℝ} (hα : -1 < α) (n k : ℕ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t *
        (generalizedLaguerre α k).eval t =
      if n = k then Real.Gamma (α + 1) * Ring.choose ((n : ℝ) + α) n else 0 :=
  integral_laguerre_mul_laguerre hα n k

/-- **[BDeSS04c, §5.3]**, p. 15: `F = e^{−|x|}|x|^α P⁺` and `G = e^{−|x|}|x|^α P⁻` are real-analytic in `ℝᵐ ∖ {0}`:
so are their real and imaginary parts `½ e^{−r} r^α` and `±½ e^{−r} r^{α−1} x`, in coordinates. -/
theorem section_5_3_analytic {m : ℕ} (α : ℝ) {y : EuclideanPoint m} (hy : y ≠ 0) :
    AnalyticAt ℝ (fun x => euclideanCliffordCoordinateEquiv m (laguerreSeedRe m α x)) y ∧
      AnalyticAt ℝ (fun x => euclideanCliffordCoordinateEquiv m (laguerreSeedIm m α x)) y :=
  ⟨analyticAt_laguerreSeedRe α hy, analyticAt_laguerreSeedIm α hy⟩

/-- **[BDeSS04c, §5.3]**, p. 15: the CK extensions `F* = F₁* + i F₂*`, `G* = F₁* − i F₂*` on an `x₀`-normal
neighbourhood of `ℝᵐ ∖ {0}`, `F*(x₀, x) = e^{−|x|} ∑ₗ x₀ˡ/ℓ! |x|^{α−2ℓ} (L^{+,+}_{ℓ,m,α} P⁺ + L^{+,−}_{ℓ,m,α} P⁻)` and
`G*(x₀, x) = e^{−|x|} ∑ₗ x₀ˡ/ℓ! |x|^{α−2ℓ} (L^{−,+}_{ℓ,m,α} P⁺ + L^{−,−}_{ℓ,m,α} P⁻)` near each `(0, x)`, `x ≠ 0`. -/
theorem section_5_3_ck {m : ℕ} (hm : m ≠ 0) (α : ℝ) :
    ∃ U, IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} U ∧
      ∃ F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
        SmoothCKMonogenicOnNhd F₁ U ∧ SmoothCKMonogenicOnNhd F₂ U ∧
        (∀ x : EuclideanPoint m, x ≠ 0 → F₁ (0, x) = laguerreSeedRe m α x ∧ F₂ (0, x) = laguerreSeedIm m α x) ∧
        ∀ x : EuclideanSpace ℝ (Fin m), x ≠ 0 → ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun k : ℕ => (t ^ k / k.factorial) •
              (((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) • laguerreCombC m α k x))
            (cliffordC m (F₁ (t, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (t, WithLp.ofLp x))) ∧
          HasSum (fun k : ℕ => (t ^ k / k.factorial) •
              (((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) • laguerreCombNegC m α k x))
            (cliffordC m (F₁ (t, WithLp.ofLp x)) - Complex.I • cliffordC m (F₂ (t, WithLp.ofLp x))) :=
  exists_laguerre_ckExtension_series hm α

/-- **[BDeSS04c, §5.3]**, p. 15: the weights generate the Clifford–Laguerre polynomials (§4.1 for the real and
imaginary parts): `(−∂)ˡF₁ + i (−∂)ˡF₂ = e^{−r} r^{α−2ℓ}(L^{+,+}_{ℓ,m,α} P⁺ + L^{+,−}_{ℓ,m,α} P⁻)`, `x ≠ 0`. -/
theorem section_5_3_generated {m : ℕ} (α : ℝ) (ℓ : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    cliffordC m (ckGenerated (laguerreSeedRe m α) ℓ (WithLp.ofLp x)) +
        Complex.I • cliffordC m (ckGenerated (laguerreSeedIm m α) ℓ (WithLp.ofLp x)) =
      ((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * ℓ) : ℝ) : ℂ) • laguerreCombC m α ℓ x :=
  ckGenerated_laguerreSeed α ℓ hx

/-- **[BDeSS04c, §5.3]**, p. 16: the similar formula for `G*`:
`(−∂)ˡF₁ − i (−∂)ˡF₂ = e^{−r} r^{α−2ℓ}(L^{−,+}_{ℓ,m,α} P⁺ + L^{−,−}_{ℓ,m,α} P⁻)`, `x ≠ 0`. -/
theorem section_5_3_generated_neg {m : ℕ} (α : ℝ) (ℓ : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    cliffordC m (ckGenerated (laguerreSeedRe m α) ℓ (WithLp.ofLp x)) -
        Complex.I • cliffordC m (ckGenerated (laguerreSeedIm m α) ℓ (WithLp.ofLp x)) =
      ((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * ℓ) : ℝ) : ℂ) • laguerreCombNegC m α ℓ x :=
  ckGenerated_laguerreSeed_neg α ℓ hx

/-- **[BDeSS04c, §5.3]**, p. 15: the recurrence relation
`L_{ℓ+1} = |x| x L_ℓ − (α − 2ℓ) x L_ℓ + x² ∂L_ℓ`, `L_ℓ = L^{+,+}_{ℓ,m,α} P⁺ + L^{+,−}_{ℓ,m,α} P⁻`, `x ≠ 0`. -/
theorem section_5_3_recurrence {m : ℕ} (α : ℝ) (ℓ : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreCombC m α (ℓ + 1) x =
      (‖x‖ : ℂ) • cliffordCoordMul (cliffordVecCL m x) (laguerreCombC m α ℓ x) -
        ((α - 2 * ℓ : ℝ) : ℂ) • cliffordCoordMul (cliffordVecCL m x) (laguerreCombC m α ℓ x) +
        cliffordCoordMul (cliffordCoordMul (cliffordVecCL m x) (cliffordVecCL m x)) (diracC m (laguerreCombC m α ℓ) x) :=
  laguerreCombC_succ α ℓ hx

/-- **[BDeSS04c, §5.3]**, p. 15: `L^{+,+}_{0,m,α} = 1` and `L^{+,−}_{0,m,α} = 0`. -/
theorem section_5_3_initial (m : ℕ) (α : ℝ) : laguerreCliffordPP m α 0 = 1 ∧ laguerreCliffordPM m α 0 = 0 :=
  ⟨laguerreCliffordPP_zero m α, laguerreCliffordPM_zero m α⟩

/-- **[BDeSS04c, §5.3]**, p. 15: `L^{+,+}_{ℓ,m,α}` is a polynomial of degree `2ℓ` in `x`. -/
theorem section_5_3_degree_pp (m : ℕ) (α : ℝ) (ℓ : ℕ) : (laguerreCliffordPP m α ℓ).natDegree = 2 * ℓ :=
  natDegree_laguerreCliffordPP m α ℓ

/-- **[BDeSS04c, §5.3]**, p. 15: `L^{+,−}_{ℓ,m,α}` has the alternating degree `2ℓ − 1` (odd `ℓ`) and `2ℓ − 2`
(even `ℓ ≥ 2`), `m ≠ 1`. -/
theorem section_5_3_degree_pm {m : ℕ} (hm : m ≠ 1) (α : ℝ) (j : ℕ) :
    (laguerreCliffordPM m α (2 * j + 1)).natDegree = 2 * (2 * j + 1) - 1 ∧
      (laguerreCliffordPM m α (2 * j + 2)).natDegree = 2 * (2 * j + 2) - 2 :=
  ⟨natDegree_laguerreCliffordPM_odd hm α j, natDegree_laguerreCliffordPM_even hm α j⟩

/-- **[BDeSS04c, §5.3]**, p. 16: the Rodrigues formula
`L^{+,+}_{ℓ,m,α} P⁺ + L^{+,−}_{ℓ,m,α} P⁻ = (−1)ˡ e^{|x|} |x|^{2ℓ−α} ∂ˡ(e^{−|x|} |x|^α P⁺)`, `x ≠ 0`. -/
theorem section_5_3_rodrigues {m : ℕ} (α : ℝ) (ℓ : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreCombC m α ℓ x = ((-1 : ℂ) ^ ℓ * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * ℓ - α) : ℝ) : ℂ)) •
      (diracC m)^[ℓ] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ α : ℝ) : ℂ) • heavisidePos m y) x :=
  laguerreCombC_eq_rodrigues α ℓ hx

/-- **[BDeSS04c, §5.3]**, p. 16: for `α > −m` and `2ℓ < t`,
`∫ L̄^{+,+}_{ℓ,m,α+2ℓ}(x) (L^{+,+}_{t,m,α+2t}(x) P⁺ + L^{+,−}_{t,m,α+2t}(x) P⁻) |x|^α e^{−|x|} dV(x) = 0`. -/
theorem section_5_3_orthogonality {m : ℕ} (hm : 2 ≤ m) {ℓ t : ℕ} (hℓt : 2 * ℓ < t) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : EuclideanSpace ℝ (Fin m), cliffordCoordMul (cliffordDagger m (clPolyEval m (laguerreCliffordPP m (α + 2 * ℓ) ℓ) x))
      (((‖x‖ ^ α * Real.exp (-‖x‖) : ℝ) : ℂ) • laguerreCombC m (α + 2 * t) t x) = 0 :=
  integral_conj_laguerreCliffordPP_mul_laguerreWaveletC hm hℓt hα

/-- **[BDeSS04c, §5.3]**, p. 16: the similar formulae for `G*`: the Rodrigues formula of `L^{−,±}_{ℓ,m,α}`, `x ≠ 0`. -/
theorem section_5_3_rodrigues_neg {m : ℕ} (α : ℝ) (ℓ : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreCombNegC m α ℓ x = ((-1 : ℂ) ^ ℓ * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * ℓ - α) : ℝ) : ℂ)) •
      (diracC m)^[ℓ] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ α : ℝ) : ℂ) • heavisideNeg m y) x :=
  laguerreCombNegC_eq_rodrigues α ℓ hx

/-- **[BDeSS04c, §5.3]**, p. 16: `L^{−,+}_{ℓ,m,α}` and `L^{−,−}_{ℓ,m,α}` are the complex conjugates of `L^{+,−}_{ℓ,m,α}`
and `L^{+,+}_{ℓ,m,α}`. -/
theorem section_5_3_conjugates (m : ℕ) (α : ℝ) (ℓ : ℕ) :
    laguerreCliffordMP m α ℓ = (laguerreCliffordPM m α ℓ).map (starRingEnd ℂ) ∧
      laguerreCliffordMM m α ℓ = (laguerreCliffordPP m α ℓ).map (starRingEnd ℂ) :=
  ⟨laguerreCliffordMP_eq_map m α ℓ, laguerreCliffordMM_eq_map m α ℓ⟩

/-- **[BDeSS04c, §5.3]**, p. 16: `ψ_{t,m,α} = (L^{+,+}_{t,m,α+2t} P⁺ + L^{+,−}_{t,m,α+2t} P⁻)|x|^α e^{−|x|}
= (−1)ᵗ ∂ᵗ(e^{−|x|}|x|^{α+2t} P⁺)`, `x ≠ 0`. -/
theorem section_5_3_wavelet {m : ℕ} (t : ℕ) (α : ℝ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreWaveletC m t α x = ((‖x‖ ^ α * Real.exp (-‖x‖) : ℝ) : ℂ) • laguerreCombC m (α + 2 * t) t x ∧
      laguerreWaveletC m t α x = (-1 : ℂ) ^ t •
        (diracC m)^[t] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ (α + 2 * t) : ℝ) : ℂ) • heavisidePos m y) x :=
  ⟨rfl, laguerreWaveletC_eq_rodrigues t α hx⟩

/-- **[BDeSS04c, §5.3]**, p. 16: for `α > −m` the wavelets are `L¹`-functions. -/
theorem section_5_3_integrable {m : ℕ} (hm : 0 < m) (t : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) :
    Integrable (laguerreWaveletC m t α) :=
  integrable_laguerreWaveletC hm t hα

/-- **[BDeSS04c, §5.3]**, p. 16: for `α > −m` and `0 < t` the wavelets have zero momentum. -/
theorem section_5_3_zero_momentum {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : EuclideanSpace ℝ (Fin m), laguerreWaveletC m t α x = 0 :=
  integral_laguerreWaveletC hm ht hα

/-- **[BDeSS04c, §5.3]**, p. 16: for `α > −m/2` the wavelets are `L²`-functions. -/
theorem section_5_3_square_integrable {m : ℕ} (hm : 0 < m) (t : ℕ) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    MemLp (laguerreWaveletC m t α) 2 :=
  memLp_two_laguerreWaveletC hm t hα

/-- **[BDeSS04c, §5.3]**, p. 16: the vanishing moments `∫ xʲ ψ_{t,m,α}(x) dV(x) = 0`, `j = 0, …, t − 1`, `α > −m`. -/
theorem section_5_3_moments {m : ℕ} (hm : 2 ≤ m) {t j : ℕ} (hj : j < t) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : EuclideanSpace ℝ (Fin m), cliffordCoordMul (vecPowC m x j) (laguerreWaveletC m t α x) = 0 :=
  integral_vecPowC_mul_laguerreWaveletC hm hj hα

/-- **[BDeSS04c, §5.3]**, p. 16: condition (i) is fulfilled, `F(ψ_{t,m,α}) F(ψ_{t,m,α})‾` is real valued, `α > −m`. -/
theorem section_5_3_real {m : ℕ} (hm : 2 ≤ m) (t : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) (u : EuclideanSpace ℝ (Fin m)) :
    ∃ c : ℝ, cliffordCoordMul (cliffordHat (laguerreWaveletC m t α) u)
      (cliffordDagger m (cliffordHat (laguerreWaveletC m t α) u)) = (c : ℂ) • cliffordC m 1 :=
  exists_cliffordHat_laguerreWaveletC_mul_dagger_eq hm t hα u

/-- **[BDeSS04c, §5.3]**, p. 16: condition (ii), `C_{t,m,α} < +∞`, for `α > −m/2` and `0 < t`. -/
theorem section_5_3_finite {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    Integrable fun u : EuclideanSpace ℝ (Fin m) => ‖cliffordHat (laguerreWaveletC m t α) u‖ ^ 2 / ‖u‖ ^ m :=
  integrable_norm_sq_cliffordHat_laguerreWaveletC_div hm ht hα

/-- **[BDeSS04c, §5.3]**, p. 16: under `α > −m/2` and `0 < t` the Clifford–Laguerre CWT is an isometry,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |F_{t,m,α}(a, b, s)|² da/a^{m+1} dV(b) ds = C_{t,m,α} ∫ |f|²`, Schwartz `f`. -/
theorem section_5_3_isometry {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : -(m : ℝ) / 2 < α)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖laguerreCWT m t α f a b s‖ ^ 2))
        ∂spinHaar m =
      ENNReal.ofReal (laguerreAdmissibility m t α * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_laguerreCWT hm ht hα f

/-- **[BDeSS04c, §5.3]**, p. 16: … and its Parseval formula `[F_{t,m,α}, G_{t,m,α}] = ⟨f, g⟩`, Schwartz signals. -/
theorem section_5_3_parseval {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : -(m : ℝ) / 2 < α)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordSpinWaveletBracket m (laguerreAdmissibility m t α) (laguerreCWT m t α f) (laguerreCWT m t α g) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_laguerreCWT hm ht hα f g

/-! ## Errata -/

/-- **[BDeSS04c, §2]**, p. 3, the Parseval formula on the line as printed, with `C_ψ = ∫ |ψ̂|²/|u| du`, is false:
for the first Hermite wavelet the integral over `a > 0` is `(C_ψ/2) ⟨f, g⟩`. -/
theorem section_2_parseval_printed :
    ¬ ∀ f g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1),
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet 1 x : ℂ))
        (cliffordWaveletTransform (hermiteWaveletLine 1) f) (cliffordWaveletTransform (hermiteWaveletLine 1) g) =
        ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_hermiteWaveletLine_printed le_rfl

end CliffordAnalysis.BDeSS04c
