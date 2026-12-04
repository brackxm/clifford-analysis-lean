/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.JacobiPolynomialLine
public import CliffordAnalysis.Transform.CliffordSphereBesselIntegral
public import CliffordAnalysis.Transform.CliffordJacobiVectorWavelet
public import CliffordAnalysis.Transform.CliffordJacobiSpinCWT
public import CliffordAnalysis.Transform.HermiteWaveletLine
public import CliffordAnalysis.Hardy.MultivectorHardyHalfSpace

/-!
# [BDeSS06d]: Clifford–Jacobi polynomials and the associated continuous wavelet transform in Euclidean space

F. Brackx, N. De Schepper and F. Sommen, "Clifford–Jacobi polynomials and the associated continuous wavelet
transform in Euclidean space," in T. Qian, M. I. Vai and Y. Xu (eds.), *Wavelet Analysis and Applications*,
Applied and Numerical Harmonic Analysis, Birkhäuser, Basel, 2007 (© 2006), pp. 185–198
(doi:10.1007/978-3-7643-7778-6_16, Zbl 1110.42008).  Read in full in two files of the corpus: the published
chapter (a 14-page scan of pp. 185–198, whose page numbers the docstrings give) and a 41-page preprint dated
2005-11-20, the longer version of the same text.  The preprint has, besides the published text, the classical
Jacobi polynomials on the line (its §3), the Fourier, Stokes and Funk–Hecke results and Proposition 2.2 (its
§2.3), the general polynomials `J^±_{1,α,β}`, `J^±_{2,α,β}`, the second form of the Rodrigues formula, Remark 5.2
on the wavelets `ψ_{t,1,β}`, and the generalized wavelets with their `Spin(m)` transform (its §6); these are stated
here too, cited by the preprint's pages and marked "preprint only".  The preprint's placeholders "volgt" are not
statements.  Published: §1, pp. 185–186: the one-dimensional CWT.  §2, pp. 187–190: the Clifford toolbox.  §3,
pp. 190–191: the general Clifford–Jacobi polynomials.  §4, pp. 192–197: the special Clifford–Jacobi polynomials,
wavelets and CWT; Remark 4.4 on the generalized ones.  The chapter has one numbered theorem (4.2), one
proposition (4.3), four remarks and the displays (2.1)–(2.3), (4.1)–(4.4).

The setting.  `ℝ_{0,m}` is `EuclideanCliffordAlgebra m`, the vector variable `x` is
`CliffordAlgebra.ι (euclideanQuadraticForm m) x`; `ℂ_m` is `CliffordCoordVec m` with the Hermitian conjugation
`cliffordDagger` and the product `cliffordCoordMul`, `a ∈ ℝ_{0,m}` read in `ℂ_m` is `cliffordC m a` and an
`ℝ_{0,m}`-valued function `cliffordCFun F`; `ψ̂(u) = ∫ e^{−i⟨x, u⟩} ψ(x) dx` is `cliffordHat`, the paper's
`𝓕 = (2π)^{−m/2} ̂`; `P^± = ½(1 ± iη)`, `η = ξ/|ξ|`, are `heavisidePos`, `heavisideNeg` and `heavisideC m (±1)`, and
an axial value `uP⁺ + vP⁻` is `axialC m u v`; `(1 − σir)^γ(1 + σir)^δ` is `jacobiAxialWeight σ γ δ r`, `(1 + x)^α`,
`(1 − x)^β` and `F = (1 + x)^α(1 − x)^β` are `jacobiOnePlusPow`, `jacobiOneMinusPow` and `jacobiWeightC` (its real
form `jacobiWeightReal`); `J^±_{ℓ,α,β}` are the complex polynomials `jacobiCliffordPlus`, `jacobiCliffordMinus` in
the vector variable, their combinations `jacobiCombC`, `jacobiCombConjC`; `(1 + |x|²)^β` is `gegenbauerWeight β`,
`J_{ℓ,β,k}` the real polynomial `jacobiVector (m + 2k) β ℓ` evaluated at `x` (`cliffordJacobiVec m k β ℓ`; `k = 0`
for `J_{ℓ,β}`), `P_k` a Clifford polynomial homogeneous of degree `k` and monogenic, `ψ_{t,β,k}` is
`cliffordJacobiWavelet m P k t β` (`P = 1`, `k = 0` for `ψ_{t,β}`); `K_ν` is `macdonaldK ν`; `f^± = P^±[f]` are
`hardyPart m (±1) f`, the half transforms `F^±` `jacobiHalfCWT m (±1) t β`, their constants `C^±`
`jacobiAdmissibility m (±1) t β`, `c₁`, `c₂` `jacobiC1`, `jacobiC2`; `[F, G]` is `cliffordWaveletBracket`.  The
Cauchy integral on `L²` and the Hardy spaces are those of [BDDeS12] (`cauchyTransformL2`, `euclideanHardyL2`,
`IsHardyUpperHS`), with values in `ℂ_{m+1}`.

Where the formal statement departs from the paper:

* "`J^±_{ℓ,α,β}` is a polynomial of degree `2ℓ`" and "`J_{ℓ,β}` is a polynomial of degree `ℓ`" are read as degree at
  most `2ℓ`, at most `ℓ` (the top coefficient of `J_{ℓ,β}` is given; both degrees drop, `section_3_degree_drop`,
  `section_4_1_degree_drop`);
* the CK extension of `F = (1 + x)^α(1 − x)^β` lives on an `x₀`-normal neighbourhood of `ℝᵐ ∖ {0}`, those of
  `(1 + x)(1 + |x|²)^β P_k` on one of `ℝᵐ`; their series hold near each `(0, x)`, in coordinates;
* `J_{1,β}`, `J_{2,β}`, `J_{3,β}` are stated as real polynomials in the vector variable;
* the Fourier transforms are stated for the unnormalized `̂ = (2π)^{m/2}𝓕` ((4.1)) or with the factor `(2π)^{−m}`
  written out ((4.2), `c₁ + c₂η`); the half transforms are defined by their frequency form (4.3), and are the
  inner products `⟨ψ^{a,b}, f^±⟩` (`section_4_3_half_cwt`);
* the decomposition `L₂ = H² ⊕ H²^⊥`, the Hilbert transform in frequency space and the Parseval formulas are stated
  for Schwartz signals, as in [BS01, §4]; the projections as boundary values of the Cauchy integral for test
  functions, as in [BS02]; the Fourier symbol of the Hilbert kernel through `ℓ`, as in [BDKD05b];
* the Parseval formulas `[F^±, G^±] = ⟨f^±, g^±⟩` take `C^± ≠ 0` (`C⁻ > 0` always; `C⁺` can vanish, see the Errata);
* the Stokes arguments of the proofs of Theorem 4.2 and Proposition 4.3 are read in their end points; the
  moment, orthogonality and Fourier statements take `m ≥ 2`.
* preprint only: Theorem 2.1 is read for `f, g ∈ L¹ ∩ L²`, where `𝓕` is the integral; Proposition 2.1 for `f` and
  `|x||f|` (i), `f`, `∂ⱼf` and `|x|^{−1}|f|` near `0` (ii) integrable; Stokes's theorem (Theorem 2.2) on a ball
  `C ⊆ Ω` of `ℝ^{n+1}`; Funk–Hecke and Proposition 2.2 for `m ≥ 2`, `P_k` the Legendre polynomial of `ℝᵐ`
  (`legendreSpace`), the printed `P_k = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}` read for `m ≥ 3` and the Chebyshev
  polynomial for `m = 2`;
* preprint only, §3: the orthogonality relation for `a + b + 2n + 1 ≠ 0` (the printed quotient is `0/0` at `n = 0`,
  `a + b = −1`); "the Gegenbauer polynomials (`a = b = α`)" as `C_n^μ = (2μ)_n/(μ + 1/2)_n P_n^{(μ−1/2, μ−1/2)}`;
  the orthogonal basis as a Hilbert basis of normalized polynomials;
* preprint only: the second line of (7) read through its two weight identities; the second Fourier transform of
  Lemma 6.1 for `(m + k + 1)/2 < −γ`, where `(1 + |x|²)^γ xP_k` is integrable (Lemma 6.1 itself holds on the whole
  range); §6.3 with `P_kP̄_k` scalar for the constants and the Parseval formulas, which take `C^± ≠ 0`; the Haar
  measure `spinHaar` has total mass `A_m`, the normalization in which `∫_{Spin(m)}` becomes `∫_{S^{m−1}}`.

Not stated: the remarks on the applications of wavelets (pp. 185–186), the definitions of left and right
monogenicity, of inner spherical monogenics and of `x₀`-normal neighbourhoods (p. 189), Remark 3.1 and the end of
Remark 4.1 (methodological remarks on the CK technique and the comparison with the ball polynomials of the paper's reference [18]),
and "candidates for mother wavelets".

The section *Errata* states the printed forms that the library refutes (`decisions.md` D25): the Parseval
formula on the line with `C_ψ` (p. 186; the integral over `a > 0` gives `C_ψ/2`, as in [BSch]); the Cauchy
integral as an isomorphism of `L₂(ℝᵐ)` onto `H²(ℝ₊^{m+1})` (p. 189; its kernel is `H²(ℝᵐ)^⊥`); the display
`∂ˡ((1 + |x|²)^β(1 + x)) = (1 + |x|²)^{β−ℓ}(1 + x)J_{ℓ,β}` without `(−1)ˡ` (p. 192); and the claim that both half
transforms are isometries (p. 196): `C⁺ = 0` when `m/2 + β + t = −1/2`, e.g. `m = 3`, `t = 1`, `β = −3`.  The
Funk–Hecke slip of [BDeSS04b] does not recur: the preprint's `A_{m−1}` is the area of `S^{m−2}`.

This file is [BDeSS06d]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial
open scoped RealInnerProductSpace
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS06d

/-! ## §1: the one-dimensional CWT (pp. 185–186) -/

/-- **[BDeSS06d, §1]**, p. 186: an admissible `ψ ∈ L¹` has `∫ ψ = 0`. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSS06d, §1]**, p. 186: an admissible real `ψ ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSS06d, §1]**, p. 186: with vanishing moments up to degree `N` the CWT filters out polynomial
behaviour of the signal up to degree `N`. -/
theorem section_1_moments {g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq : q ∈ polyBelow 1 (N + 1)) (c : CliffordCoordVec 1) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin 1)) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow_eq_zero hg hq c ha b

/-! ## §2: the Clifford toolbox (pp. 187–190) -/

/-- **[BDeSS06d, §2]**, p. 188: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSS06d, §2]**, p. 188: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BDeSS06d, §2]**, p. 188: the Hermitian conjugate `λ† = ∑ λ_A^c ē_A` is conjugate linear. -/
theorem section_2_hermitian_conjugate {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BDeSS06d, §2]**, p. 188: the vector variable `x = ∑ eⱼxⱼ`. -/
theorem section_2_vector {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      ∑ i, x i • CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) :=
  ι_eq_sum_smul_generator x

/-- **[BDeSS06d, §2]**, p. 188: every `s ∈ Spin(m)` is a product `ω₁ ⋯ ω₂ₗ` of an even number of unit
vectors. -/
theorem section_2_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) = (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_spinGroup hm s

/-- **[BDeSS06d, §2]**, p. 188: conversely every product `ω₁ ⋯ ω₂ₗ` of unit vectors lies in `Spin(m)`. -/
theorem section_2_spin_prod {m : ℕ} {w : List (Fin m → ℝ)} (he : Even w.length)
    (hw : ∀ u ∈ w, ∑ k, u k ^ 2 = 1) :
    (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod ∈ spinGroup (euclideanQuadraticForm m) :=
  list_prod_map_ι_mem_spinGroup he hw

/-- **[BDeSS06d, §2]**, p. 188: `Spin(m)` covers `SO(m)`. -/
theorem section_2_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BDeSS06d, §2]**, p. 188: the covering is two-fold. -/
theorem section_2_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔ (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

/-- **[BDeSS06d, §2]**, p. 188: the rotation of `s ∈ Spin(m)` is `T(x) = s x s̄`. -/
theorem section_2_rotation {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanVec (spinSandwich s x) =
      (s : EuclideanCliffordAlgebra m) * euclideanVec x * star (s : EuclideanCliffordAlgebra m) :=
  euclideanVec_spinSandwich s x

/-- **[BDeSS06d, §2]**, p. 189: a real-analytic function on an open `Ω ⊆ ℝᵐ` has a CK extension, monogenic
on an `x₀`-normal neighbourhood of `Ω`. -/
theorem section_2_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm hΩ hf

/-- **[BDeSS06d, §2]**, p. 189: the CK extension is unique on an `x₀`-normal neighbourhood. -/
theorem section_2_ck_unique {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint m)} {U : Set (ℝ × EuclideanPoint m)}
    (hU : IsX0NormalNhd Ω U) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U) (h : ∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) :
    Set.EqOn F₁ F₂ U :=
  hU.eqOn_of_smoothCKMonogenicOnNhd hm h₁ h₂ h

/-- **[BDeSS06d, (2.1)]**, p. 189: the CK extension is `f*(x₀, x) = ∑ₗ (−1)ˡ x₀ˡ/ℓ! ∂ˡ f(x)` near `x₀ = 0`, in
coordinates. -/
theorem formula_2_1 {m : ℕ} (hm : m ≠ 0) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ y ∈ Ω, F (0, y) = f y) {x : EuclideanPoint m} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun k => (t ^ k / k.factorial) •
          euclideanCliffordCoordinateEquiv m ((fun g => -smoothDirac g)^[k] f x))
        (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU hF hΩ hf hx hxU

/-- **[BDeSS06d, §2]**, p. 189: `E(x₀, x) = (1/A_{m+1})(x₀ − x)/|x₀ + x|^{m+1}` is the fundamental solution of the
Cauchy–Riemann operator. -/
theorem section_2_fundamental_solution {m : ℕ} :
    ckDistributionalDirac m (ckOfFun (ckFundamentalSolution m)) = ckDelta m :=
  ckDistributionalDirac_ckFundamentalSolution

/-- **[BDeSS06d, §2]**, p. 189, corrected (see `section_2_cauchy_isomorphism_printed`): the Cauchy integral maps
`L²(ℝᵐ)` into `H²(ℝ₊^{m+1})`, and the boundary value map is an isomorphism `H²(ℝ₊^{m+1}) ≅ H²(ℝᵐ)` inverse to
the Cauchy integral on `H²(ℝᵐ)`, `m ≥ 1`. -/
theorem section_2_cauchy_isomorphism {m : ℕ} (hm : 0 < m) :
    (∀ f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      IsHardyUpperHS (cauchyTransformL2 m f)) ∧
    (∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∃ g ∈ euclideanHardyL2 m, ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q) ∧
    ∀ g ∈ euclideanHardyL2 m, ∀ g' ∈ euclideanHardyL2 m,
      (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cauchyTransformL2 m g q = cauchyTransformL2 m g' q) → g = g' :=
  cauchyTransformL2_hardy_iso hm

/-- **[BDeSS06d, §2]**, p. 189: `P⁺f = lim_{x₀→0+} C[f] = ½f + ½H[f]` and `P⁻f = −lim_{x₀→0−} C[f] = ½f − ½H[f]`,
for a Clifford-valued test function `f`. -/
theorem section_2_projections {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyTransform_plemelj hm hf hfc x

/-- **[BDeSS06d, §2]**, p. 189: `L₂(ℝᵐ) = H²(ℝᵐ) ⊕ H²(ℝᵐ)^⊥` on Schwartz signals: `f = f⁺ + f⁻` with
`⟨f⁺, g⁻⟩ = 0`, `f^± = P^±[f]`. -/
theorem section_2_decomposition {m : ℕ} (hm : 0 < m)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    (∀ x, hardyPart m 1 f x + hardyPart m (-1) f x = f x) ∧
      ∫ x, cliffordPairingC m (hardyPart m 1 f x) (hardyPart m (-1) g x) = 0 :=
  ⟨hardyPart_add f, integral_cliffordPairingC_hardyPart_one_neg hm f g⟩

/-- **[BDeSS06d, §2]**, p. 190: the Fourier transform of the Hilbert kernel is `iη`, `η = ξ/|ξ|` (read
through `ℓ`), i.e. `𝓕[H[f]](ξ) = iη 𝓕[f](ξ)`. -/
theorem section_2_hilbert_fourier {m : ℕ} (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (FourierTransform.fourier (hilbertFamily m ℓ))
      (fun ξ => Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) :=
  isFunctionDist_fourier_hilbertFamily hm ℓ

/-- **[BDeSS06d, §2]**, p. 190: in frequency space `P^±[f] = ½(1 ± iη) 𝓕[f]` and their difference is
`H[f] = iη 𝓕[f]`: `f⁺ − f⁻ = (2π)^{−m} ∫ e^{i⟨x, ξ⟩} iη f̂(ξ) dξ`, for Schwartz `f`. -/
theorem section_2_hilbert_frequency {m : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m))
    (x : EuclideanSpace ℝ (Fin m)) :
    hardyPart m 1 f x - hardyPart m (-1) f x = (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) •
      cliffordCoordMul (Complex.I • cliffordC m (euclideanVec (‖ξ‖⁻¹ • ξ))) (cliffordHat f ξ) :=
  hardyPart_sub f x

/-- **[BDeSS06d, (2.2)]**, p. 190: the Clifford–Heaviside functions `P^± = ½(1 ± iη)` satisfy `P⁺ + P⁻ = 1`,
`P⁺P⁻ = P⁻P⁺ = 0`, `(P⁺)² = P⁺`, `(P⁻)² = P⁻`, `η = ξ/|ξ|`, `ξ ≠ 0`. -/
theorem formula_2_2 {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    heavisidePos m ξ + heavisideNeg m ξ = cliffordC m 1 ∧
      cliffordCoordMul (heavisidePos m ξ) (heavisideNeg m ξ) = 0 ∧
      cliffordCoordMul (heavisideNeg m ξ) (heavisidePos m ξ) = 0 ∧
      cliffordCoordMul (heavisidePos m ξ) (heavisidePos m ξ) = heavisidePos m ξ ∧
      cliffordCoordMul (heavisideNeg m ξ) (heavisideNeg m ξ) = heavisideNeg m ξ :=
  heaviside_relations hξ

/-- **[BDeSS06d, (2.3)]**, p. 190: `ξ P^± = ∓i|ξ| P^±`, acting on `y ∈ ℂ_m`, `ξ ≠ 0`, `σ = ±1`. -/
theorem formula_2_3 {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (y : CliffordCoordVec m) :
    cliffordCoordMul (cliffordVecCL m ξ) (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y) =
      (-σ * Complex.I * ‖ξ‖) • cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y :=
  cliffordCoordMul_vec_heavisideC hξ hσ y

/-! ## §2.3 of the preprint: some useful results (preprint only, pp. 11–13)

`𝓕 = (2π)^{−m/2}` times `cliffordHat`, written out. -/

/-- **[BDeSS06d, Theorem 2.1]** (preprint only, p. 11): the Fourier transform is an isometry,
`⟨f, g⟩ = ⟨𝓕[f], 𝓕[g]⟩` and `‖f‖₂ = ‖𝓕[f]‖₂`, read for `f, g ∈ L¹ ∩ L²`, where `𝓕` is the integral. -/
theorem theorem_2_1 {m : ℕ} {f g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hfm : Measurable f)
    (hf1 : Integrable f) (hf2 : MemLp f 2) (hgm : Measurable g) (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫ x, cliffordPairingC m (f x) (g x) =
        ∫ ξ, cliffordPairingC m ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ)
          ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat g ξ) ∧
      ∫ x, ‖f x‖ ^ 2 = ∫ ξ, ‖(2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ‖ ^ 2 :=
  ⟨integral_cliffordPairingC_eq_normalizedCliffordHat hfm hf1 hf2 hgm hg1 hg2,
    integral_norm_sq_eq_normalizedCliffordHat hfm hf1 hf2⟩

/-- **[BDeSS06d, Proposition 2.1 (i)]** (preprint only, p. 11): `𝓕[x f(x)](ξ) = i∂_ξ 𝓕[f](ξ)`, for `f` and
`|x| |f|` integrable. -/
theorem proposition_2_1_i {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf : Integrable f)
    (hxf : Integrable fun x => ‖x‖ * ‖f x‖) (ξ : EuclideanSpace ℝ (Fin m)) :
    (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat (fun x => cliffordCoordMul (cliffordVecCL m x) (f x)) ξ =
      Complex.I • diracC m (fun ξ => (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ) ξ :=
  normalizedCliffordHat_cliffordVecCL_mul hf hxf ξ

/-- **[BDeSS06d, Proposition 2.1 (ii)]** (preprint only, p. 11): `𝓕[∂_x f](ξ) = iξ 𝓕[f](ξ)`, for `f`
differentiable off the origin with `f`, `∂ⱼf` and `|x|^{−1}|f|` (near `0`) integrable. -/
theorem proposition_2_1_ii {m : ℕ} (hm : 0 < m) {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m}
    (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hint : Integrable f)
    (hint' : ∀ j : Fin m, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single j 1))
    (h0 : IntegrableOn (fun x => ‖x‖⁻¹ * ‖f x‖) (Metric.ball 0 1)) (ξ : EuclideanSpace ℝ (Fin m)) :
    (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat (diracC m f) ξ =
      Complex.I • cliffordCoordMul (cliffordVecCL m ξ) ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ) :=
  normalizedCliffordHat_diracC hm hdiff hint hint' h0 ξ

/-- **[BDeSS06d, Theorem 2.2]** (preprint only, pp. 11–12): Stokes's theorem
`∫_{∂C} f dσ_x g = ∫_C [(f∂_x)g + f(∂_x g)] dV`, read on a ball `C ⊆ Ω` of `ℝ^{n+1}`, `f, g ∈ C¹(Ω)`. -/
theorem theorem_2_2 {n : ℕ} {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hC : euclideanClosedBall c R ⊆ Ω) (hf : CliffordContDiffOn 1 f Ω)
    (hg : CliffordContDiffOn 1 g Ω) :
    ballFluxMul c R f g = ∫ x in euclideanBall c R,
      cliffordCoordinates (fun y => smoothRightDirac f y * g y + f y * smoothDirac g y) x :=
  CliffordAnalysis.ballFluxMul_eq_integral hR hΩ hC hf hg

/-- **[BDeSS06d, Theorem 2.2]** (preprint only, p. 12), `f ≡ 1`: `∫_{∂C} dσ_x g = ∫_C ∂_x g dV`. -/
theorem theorem_2_2_one {n : ℕ} {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hC : euclideanClosedBall c R ⊆ Ω) (hg : CliffordContDiffOn 1 g Ω) :
    ballFluxMul c R (fun _ => 1) g = ∫ x in euclideanBall c R, cliffordCoordinates (smoothDirac g) x :=
  ballFluxMul_one_eq_integral_stokes hR hΩ hC hg

/-- **[BDeSS06d, Theorem 2.3]** (preprint only, p. 12): the Funk–Hecke theorem
`∫_{S^{m−1}} f(⟨ω, η⟩) S_k(ω) dS(ω) = A_{m−1} S_k(η) ∫_{−1}^{1} f(t)(1 − t²)^{(m−3)/2} P_k(t) dt`,
`A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)`, `P_k` the Legendre polynomial of degree `k` in `ℝᵐ`, `m ≥ 2`. -/
theorem theorem_2_3 {m : ℕ} (hm : 2 ≤ m) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ}
    {p : MvPolynomial (Fin m) ℝ} (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m) :
    ∫ ω : unitSphere m, f ⟪(ω : EuclideanSpace ℝ (Fin m)), (η : EuclideanSpace ℝ (Fin m))⟫ *
        MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p ∂sphereMeasure m =
      2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p *
        ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t :=
  integral_sphere_comp_inner_mul_solidHarmonic hm hf hp η

/-- **[BDeSS06d, Proposition 2.2]** (preprint only, p. 12): for `r, ρ > 0`,
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = (−i)^k (2π)^{m/2} S_k(η) (ρr)^{1−m/2} J_{k+m/2−1}(ρr)`, `m ≥ 2`. -/
theorem proposition_2_2 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : EuclideanSpace ℝ (Fin m)),
        (η : EuclideanSpace ℝ (Fin m))⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p : ℂ) ∂sphereMeasure m =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p *
        (ρ * r) ^ (1 - (m : ℝ) / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ) :=
  integral_sphere_cexp_neg_inner_mul_solidHarmonic hm hp η hr hρ

/-- **[BDeSS06d, proof of Proposition 2.2]** (preprint only, p. 13): Funk–Hecke gives
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = A_{m−1} S_k(η) ∫_{−1}^{1} exp(−irρt)(1 − t²)^{(m−3)/2} P_k(t) dt`. -/
theorem proposition_2_2_funk_hecke {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m) (r ρ : ℝ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : EuclideanSpace ℝ (Fin m)),
        (η : EuclideanSpace ℝ (Fin m))⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p : ℂ) ∂sphereMeasure m =
      ((2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (-(Complex.I * (r * ρ * t))) *
          (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) :=
  integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_legendre hm hp η r ρ

/-- **[BDeSS06d, (5)]** (preprint only, p. 13): by `P_k(−t) = (−1)^k P_k(t)`,
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = (−1)^k A_{m−1} S_k(η) ∫_{−1}^{1} exp(irρt)(1 − t²)^{(m−3)/2} P_k(t) dt`. -/
theorem formula_5 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) (η : unitSphere m) (r ρ : ℝ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : EuclideanSpace ℝ (Fin m)),
        (η : EuclideanSpace ℝ (Fin m))⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p : ℂ) ∂sphereMeasure m =
      (-1) ^ k * ((2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (r * ρ * t)) *
          (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) :=
  integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_neg_one_pow hm hp η r ρ

/-- **[BDeSS06d, proof of Proposition 2.2]** (preprint only, p. 13), citing [18]: for `r, ρ > 0`,
`∫_{−1}^{1} exp(irρt)(1 − t²)^{(m−3)/2} P_k(t) dt = i^k 2^{m/2−1} √π Γ((m − 1)/2) (ρr)^{1−m/2} J_{k+m/2−1}(ρr)`,
`m ≥ 2` (Gegenbauer's integral for `m ≥ 3`, the Chebyshev case for `m = 2`). -/
theorem proposition_2_2_bessel {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (r * ρ * t)) *
        (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) =
      Complex.I ^ k * ((2 ^ ((m : ℝ) / 2 - 1) * √π * Gamma (((m : ℝ) - 1) / 2) *
        (ρ * r) ^ (1 - (m : ℝ) / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ) :=
  integral_cexp_mul_legendreSpace hm k hr hρ

/-! ## §3 of the preprint: the Jacobi polynomials on the real line (preprint only, p. 14) -/

/-- **[BDeSS06d, §3]** (preprint only, p. 14): Rodrigues' formula
`P_n^{(a,b)}(x) = (−1)ⁿ/(n! 2ⁿ) (1 − x)^{−a}(1 + x)^{−b} dⁿ/dxⁿ[(1 − x)^{a+n}(1 + x)^{b+n}]` on `(−1, 1)`. -/
theorem preprint_section_3_rodrigues (n : ℕ) (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    (jacobiP n a b).eval x = (-1) ^ n / (n.factorial * 2 ^ n) * ((1 - x) ^ a * (1 + x) ^ b)⁻¹ *
      iteratedDeriv n (fun y : ℝ => (1 - y) ^ (a + n) * (1 + y) ^ (b + n)) x :=
  jacobiP_eq_rodrigues n a b hx

/-- **[BDeSS06d, §3]** (preprint only, p. 14): for `a, b > −1` the `P_n^{(a,b)}` constitute an orthogonal basis of
`L²(]−1, 1[, (1 − x)^a (1 + x)^b dx)`: their span is dense, and the normalized ones form a Hilbert basis. -/
theorem preprint_section_3_basis {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    (Submodule.span ℝ (Set.range (jacobiLp ha hb))).topologicalClosure = ⊤ ∧
      ∃ B : HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (jacobiMeasure a b)),
        ∀ n, B n = (Real.sqrt (jacobiNormSq a b n))⁻¹ • jacobiLp ha hb n :=
  ⟨span_jacobiLp_closure_eq_top ha hb, jacobiHilbertBasis ha hb, fun n => by simp [jacobiLpNormalized]⟩

/-- **[BDeSS06d, §3]** (preprint only, p. 14): the orthogonality relation
`∫_{−1}^{1} P_n^{(a,b)} P_m^{(a,b)} (1 − x)^a (1 + x)^b dx
= Γ(a + n + 1)Γ(b + n + 1)/(n! Γ(a + b + n + 1)) · 2^{a+b+1}/(a + b + 2n + 1) δ_{n,m}`, `a, b > −1`, read for
`a + b + 2n + 1 ≠ 0` (at `n = 0`, `a + b = −1` the printed quotient is `0/0`). -/
theorem preprint_section_3_orthogonality {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ}
    (h : a + b + 2 * n + 1 ≠ 0) (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (jacobiP n a b).eval x * (jacobiP m a b).eval x * ((1 - x) ^ a * (1 + x) ^ b) =
      if n = m then Real.Gamma (a + n + 1) * Real.Gamma (b + n + 1) /
        (n.factorial * Real.Gamma (a + b + n + 1)) * (2 ^ (a + b + 1) / (a + b + 2 * n + 1))
      else 0 :=
  integral_jacobiP_mul_jacobiP_eq ha hb h m

/-- **[BDeSS06d, §3]** (preprint only, p. 14): the recurrence relation, `n ≥ 2`,
`2n(a + b + n)(a + b + 2n − 2) P_n = [(a + b + 2n − 2)₃ x + (a² − b²)(a + b + 2n − 1)] P_{n−1}
− 2(a + n − 1)(b + n − 1)(a + b + 2n) P_{n−2}`. -/
theorem preprint_section_3_recurrence {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    2 * n * (a + b + n) * (a + b + 2 * n - 2) * (jacobiP n a b).eval x =
      ((ascPochhammer ℝ 3).eval (a + b + 2 * n - 2) * x + (a ^ 2 - b ^ 2) * (a + b + 2 * n - 1)) *
          (jacobiP (n - 1) a b).eval x -
        2 * (a + n - 1) * (b + n - 1) * (a + b + 2 * n) * (jacobiP (n - 2) a b).eval x :=
  jacobiP_recurrence ha hb hn x

/-- **[BDeSS06d, §3]** (preprint only, p. 14): the Pochhammer symbol `(a)_n = a(a + 1)⋯(a + n − 1) = Γ(a + n)/Γ(a)`,
`a > 0`. -/
theorem preprint_section_3_pochhammer {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = ∏ j ∈ Finset.range n, (a + j) ∧
      (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) / Real.Gamma a :=
  ⟨ascPochhammer_eval_eq_prod_range n a, by
    rw [Gamma_add_nat_eq_ascPochhammer_mul ha, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos ha).ne']⟩

/-- **[BDeSS06d, §3]** (preprint only, p. 14): `P_n^{(a,b)}(−x) = (−1)ⁿ P_n^{(b,a)}(x)`. -/
theorem preprint_section_3_symmetry (n : ℕ) (a b x : ℝ) :
    (jacobiP n a b).eval (-x) = (-1) ^ n * (jacobiP n b a).eval x :=
  jacobiP_eval_neg n a b x

/-- **[BDeSS06d, §3]** (preprint only, p. 14): the Gegenbauer (`a = b`, read as `C_n^μ` a multiple of
`P_n^{(μ−1/2, μ−1/2)}`), Legendre (`a = b = 0`) and Chebyshev (`a = b = −1/2`) polynomials are Jacobi polynomials. -/
theorem preprint_section_3_special_cases {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    gegenbauerPolynomial μ n =
        C ((ascPochhammer ℝ n).eval (2 * μ) / (ascPochhammer ℝ n).eval (μ + 1 / 2)) *
          jacobiP n (μ - 1 / 2) (μ - 1 / 2) ∧
      jacobiP n 0 0 = gegenbauerPolynomial (1 / 2) n ∧
      Chebyshev.T ℝ n = C (n.factorial / (ascPochhammer ℝ n).eval (1 / 2)) * jacobiP n (-1 / 2) (-1 / 2) :=
  ⟨gegenbauerPolynomial_eq_jacobiP_of_lt hμ n, jacobiP_zero_zero n, chebyshev_T_eq_jacobiP n⟩

/-! ## §3: the general Clifford–Jacobi polynomials (pp. 190–191) -/

/-- **[BDeSS06d, §3]**, p. 190: `F(x) = (1 + x)^α (1 − x)^β = (1 − ir)^α(1 + ir)^β P⁺ + (1 + ir)^α(1 − ir)^β P⁻`, with
`(1 + x)^α := (1 − ir)^α P⁺ + (1 + ir)^α P⁻` and `(1 − x)^β := (1 + ir)^β P⁺ + (1 − ir)^β P⁻`, `x ≠ 0`. -/
theorem section_3_weight {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) (α β : ℝ) :
    cliffordCoordMul (jacobiOnePlusPow m α x) (jacobiOneMinusPow m β x) = jacobiWeightC m α β x :=
  jacobiOnePlusPow_mul hx α β

/-- **[BDeSS06d, §3]**, p. 190: the second term is the complex conjugate of the first, and `F` takes its values
in `ℝ_{0,m}`: `F(x) = Re w + (−Im w/r) x`, `w = (1 − ir)^α (1 + ir)^β`. -/
theorem section_3_real {m : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    starRingEnd ℂ (jacobiAxialWeight 1 α β ‖x‖) = jacobiAxialWeight (-1) α β ‖x‖ ∧
      jacobiWeightC m α β x = cliffordC m (jacobiWeightReal m α β (WithLp.ofLp x)) :=
  ⟨conj_jacobiAxialWeight 1 α β ‖x‖, jacobiWeightC_eq α β x⟩

/-- **[BDeSS06d, §3]**, p. 191: the CK extension `F*` of `F`, monogenic on an `x₀`-normal neighbourhood of
`ℝᵐ ∖ {0}`, `F*(0, x) = F(x)`, with
`F*(x₀, x) = ∑ₗ x₀ˡ/ℓ! r^{−ℓ} ((1 − ir)^{α−ℓ}(1 + ir)^{β−ℓ}[J⁺_ℓ P⁺ + J⁻_ℓ P⁻] + (1 + ir)^{α−ℓ}(1 − ir)^{β−ℓ}[(J⁻_ℓ)^c P⁺ +
(J⁺_ℓ)^c P⁻])` near each `(0, x)`, in coordinates, `m ≥ 1`. -/
theorem section_3_ck_extension {m : ℕ} (hm : m ≠ 0) (α β : ℝ) :
    ∃ U, IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x : EuclideanPoint m, x ≠ 0 → F (0, x) = jacobiWeightReal m α β x) ∧
        ∀ x : EuclideanSpace ℝ (Fin m), x ≠ 0 → ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • (((‖x‖ ^ (-(ℓ : ℝ)) : ℝ) : ℂ) •
              (jacobiAxialWeight 1 (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombC m α β ℓ x +
                jacobiAxialWeight (-1) (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombConjC m α β ℓ x)))
            (cliffordC m (F (t, WithLp.ofLp x))) :=
  exists_jacobi_axial_ckExtension hm α β

/-- **[BDeSS06d, §3]**, p. 191: `J⁺_{0,α,β} = 1` and `J⁻_{0,α,β} = 0`. -/
theorem section_3_initial (m : ℕ) (α β : ℝ) : jacobiCliffordPlus m α β 0 = 1 ∧ jacobiCliffordMinus m α β 0 = 0 :=
  ⟨jacobiCliffordPlus_zero m α β, jacobiCliffordMinus_zero m α β⟩

/-- **[BDeSS06d, §3]**, p. 191: the recurrence relation
`J⁺_{ℓ+1}P⁺ + J⁻_{ℓ+1}P⁻ = i((α − ℓ)(1 + ir) − (β − ℓ)(1 − ir)) x (J⁺_ℓP⁺ + J⁻_ℓP⁻) + iℓ(1 + |x|²)(−J⁺_ℓP⁺ + J⁻_ℓP⁻)
− (1 + |x|²) r ∂(J⁺_ℓP⁺ + J⁻_ℓP⁻)`, `x ≠ 0`. -/
theorem section_3_recurrence {m : ℕ} (α β : ℝ) (ℓ : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    jacobiCombC m α β (ℓ + 1) x =
      (Complex.I * ((α - ℓ) * (1 + Complex.I * ‖x‖) - (β - ℓ) * (1 - Complex.I * ‖x‖))) •
          cliffordCoordMul (cliffordVecCL m x) (jacobiCombC m α β ℓ x) +
        (Complex.I * ℓ * (1 + ‖x‖ ^ 2)) •
          (-cliffordCoordMul (clPolyEval m (jacobiCliffordPlus m α β ℓ) x) (heavisidePos m x) +
            cliffordCoordMul (clPolyEval m (jacobiCliffordMinus m α β ℓ) x) (heavisideNeg m x)) -
        ((1 + ‖x‖ ^ 2) * ‖x‖ : ℂ) • diracC m (jacobiCombC m α β ℓ) x :=
  jacobiCombC_succ α β ℓ hx

/-- **[BDeSS06d, §3]**, p. 191: "`J^±_{ℓ,α,β}` is a polynomial of degree `2ℓ`", read as degree at most `2ℓ` (see
`section_3_degree_drop`). -/
theorem section_3_degree (m : ℕ) (α β : ℝ) (ℓ : ℕ) :
    (jacobiCliffordPlus m α β ℓ).natDegree ≤ 2 * ℓ ∧ (jacobiCliffordMinus m α β ℓ).natDegree ≤ 2 * ℓ :=
  ⟨natDegree_jacobiCliffordPlus_le m α β ℓ, natDegree_jacobiCliffordMinus_le m α β ℓ⟩

/-- **[BDeSS06d, §3]**, p. 191: the degree can drop: for `α + β = (1 − m)/2` the polynomial `J⁺_{1,α,β}` has degree
`< 2`. -/
theorem section_3_degree_drop (m : ℕ) {α β : ℝ} (h : α + β = (1 - m) / 2) :
    (jacobiCliffordPlus m α β 1).natDegree < 2 :=
  jacobiCliffordPlus_one_natDegree_lt m h

/-- **[BDeSS06d, §3]**, p. 191: the Rodrigues formula
`∂ˡ((1 + x)^α(1 − x)^β) = (−1)ˡ r^{−ℓ}((1 − ir)^{α−ℓ}(1 + ir)^{β−ℓ}(J⁺_ℓP⁺ + J⁻_ℓP⁻) + (1 + ir)^{α−ℓ}(1 − ir)^{β−ℓ}
(J⁺_ℓP⁺ + J⁻_ℓP⁻)^c)`, `x ≠ 0`. -/
theorem section_3_rodrigues {m : ℕ} (α β : ℝ) (ℓ : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    (diracC m)^[ℓ] (jacobiWeightC m α β) x =
      ((-1 : ℂ) ^ ℓ * ((‖x‖ ^ (-(ℓ : ℝ)) : ℝ) : ℂ)) • (jacobiAxialWeight 1 (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombC m α β ℓ x +
        jacobiAxialWeight (-1) (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombConjC m α β ℓ x) :=
  iterate_diracC_jacobiWeightC α β ℓ hx

/-! ## §4.1: the special Clifford–Jacobi polynomials (pp. 192–193) -/

/-- **[BDeSS06d, §4.1]**, p. 192: for `α = β + 1`, `F(x) = (1 + x)^{β+1}(1 − x)^β = (1 + x)(1 + |x|²)^β`, `x ≠ 0`. -/
theorem section_4_1_weight {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) (β : ℝ) :
    jacobiWeightC m (β + 1) β x = (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) • (cliffordC m 1 + cliffordVecCL m x) :=
  jacobiWeightC_succ_self hx β

/-- **[BDeSS06d, §4.1]**, p. 192, corrected (see `section_4_1_display_printed`):
`∂ˡ((1 + |x|²)^β (1 + x)) = (−1)ˡ (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β}(x)`. -/
theorem section_4_1_display {m : ℕ} (β : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
        cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y)) x =
      ((-1 : ℝ) ^ ℓ * gegenbauerWeight (β - ℓ) x) • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
        cliffordJacobiVec m 0 β ℓ x * cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x) :=
  iterate_smoothDirac_jacobiWeight ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one
    β ℓ x

/-- **[BDeSS06d, §4.1]**, p. 192: "`J_{ℓ,β}` is a polynomial of degree `ℓ` in the vector variable", read as degree
at most `ℓ`, with the top coefficient `∏_{i<ℓ} −(2(β − i) + B_{i+1})`, `B_j = j` (`j` even), `j + m − 1` (`j` odd). -/
theorem section_4_1_degree (m : ℕ) (β : ℝ) (ℓ : ℕ) :
    (jacobiVector m β ℓ).natDegree ≤ ℓ ∧
      (jacobiVector m β ℓ).coeff ℓ = ∏ i ∈ Finset.range ℓ, -(2 * (β - i) + vectorDiracConstant m (i + 1)) :=
  jacobiVector_coeff_top m β ℓ

/-- **[BDeSS06d, §4.1]**, p. 192: the degree can drop: `J_{1,−m/2} = m` is constant. -/
theorem section_4_1_degree_drop (μ : ℝ) : (jacobiVector μ (-μ / 2) 1).natDegree < 1 :=
  jacobiVector_one_natDegree_lt μ

/-- **[BDeSS06d, §4.1]**, p. 192: the CK extension of `F(x) = (1 + |x|²)^β (1 + x)`, monogenic on an `x₀`-normal
neighbourhood of `ℝᵐ`, with `F*(x₀, x) = ∑ₗ x₀ˡ/ℓ! (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β}(x)` near each `(0, x)`, in
coordinates. -/
theorem section_4_1_ck_extension {m : ℕ} (hm : m ≠ 0) (β : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = gegenbauerWeight β x • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
          cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x)) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m
              (gegenbauerWeight (β - ℓ) x • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
                cliffordJacobiVec m 0 β ℓ x * cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x)))
            (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  exists_jacobi_ckExtension hm ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one β

/-- **[BDeSS06d, Remark 4.1]**, p. 192: for `G(x) = (1 + x)ⁿ (1 + |x|²)^β`, `n ≥ 1`,
`∂ˡG = (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β,n}(x)` with `J_{ℓ,β,n}` of degree at most `n + ℓ − 1`. -/
theorem remark_4_1 {m : ℕ} {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (ℓ : ℕ) :
    ∃ J : ℝ[X], J.natDegree ≤ n + ℓ - 1 ∧ ∀ x : EuclideanPoint m,
      smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • (1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) ^ n) x =
        gegenbauerWeight (β - ℓ) x • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
          Polynomial.aeval (CliffordAlgebra.ι (euclideanQuadraticForm m) x) J) :=
  exists_jacobi_pow_rodrigues hn β ℓ

/-- **[BDeSS06d, Remark 4.1]**, p. 192: the form `(1 + |x|²)^{β−ℓ} (1 + x)ⁿ J*_{ℓ,β,n}` is not available for `n ≥ 2`:
already for `ℓ = 1` the factor `(1 + X)ⁿ` does not divide the polynomial of `∂G` in the vector variable, `m ≥ 2`. -/
theorem remark_4_1_obstruction {m : ℕ} (hm : 2 ≤ m) (β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ¬ (1 + X) ^ n ∣ weightedVectorSeq m β ((1 + X) ^ n) 1 :=
  not_one_add_X_pow_dvd_weightedVectorSeq (by norm_cast; omega) β hn

/-- **[BDeSS06d, §4.1]**, p. 192: the recurrence relation `J_{ℓ+1,β}(x) = 2(ℓ − β) x J_{ℓ,β}(x) + (x − 1) ∂((1 + x) J_{ℓ,β}(x))`. -/
theorem section_4_1_recurrence {m : ℕ} (β : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordJacobiVec m 0 β (ℓ + 1) x =
      (2 * ((ℓ : ℝ) - β)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordJacobiVec m 0 β ℓ x) +
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x - 1) *
          smoothDirac (fun y => (1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) * cliffordJacobiVec m 0 β ℓ y) x :=
  cliffordJacobiVec_succ β ℓ x

/-- **[BDeSS06d, §4.1]**, p. 193: `J_{1,β}(x) = m − (2β + m)x`, in the vector variable. -/
theorem section_4_1_J1 (m : ℕ) (β : ℝ) : jacobiVector m β 1 = C (m : ℝ) - C (2 * β + m) * X :=
  jacobiVector_one m β

/-- **[BDeSS06d, §4.1]**, p. 193: `J_{2,β}(x) = −2βm − 4βx + 2β(2β + m)x²`, in the vector variable. -/
theorem section_4_1_J2 (m : ℕ) (β : ℝ) :
    jacobiVector m β 2 = C (-2 * β * m) - C (4 * β) * X + C (2 * β * (2 * β + m)) * X ^ 2 :=
  jacobiVector_two m β

/-- **[BDeSS06d, §4.1]**, p. 193: `J_{3,β}(x) = −2βm(m + 2) + 2β(2βm + 4β − 4 + m²)x + 2β(−4 + 4β + 2βm + m²)x²
+ 2β(2β + m)(2 − 2β − m)x³`, in the vector variable. -/
theorem section_4_1_J3 (m : ℕ) (β : ℝ) :
    jacobiVector m β 3 = C (-2 * β * m * (m + 2)) + C (2 * β * (2 * β * m + 4 * β - 4 + m ^ 2)) * X +
      C (2 * β * (-4 + 4 * β + 2 * β * m + m ^ 2)) * X ^ 2 + C (2 * β * (2 * β + m) * (2 - 2 * β - m)) * X ^ 3 :=
  jacobiVector_three m β

/-- **[BDeSS06d, §4.1]**, p. 193: the Rodrigues formula
`J_{ℓ,β}(x) = (−1)ˡ (1 + |x|²)^{ℓ−β} (1 + x)^{−1} ∂ˡ((1 + x)(1 + |x|²)^β)`, `(1 + x)^{−1} = (1 + |x|²)^{−1}(1 − x)`. -/
theorem section_4_1_rodrigues {m : ℕ} (β : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordJacobiVec m 0 β ℓ x * cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x =
      ((-1 : ℝ) ^ ℓ * gegenbauerWeight (ℓ - β) x) • (((1 + euclideanNormSq x)⁻¹ •
        (1 - CliffordAlgebra.ι (euclideanQuadraticForm m) x)) *
        smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
          cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y)) x) :=
  cliffordJacobiVec_mul_eq_rodrigues ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one
    β ℓ x

/-- **[BDeSS06d, (7)]** (preprint only, p. 18): the second form of the Rodrigues formula,
`(1 − x)^{ℓ−β}(1 + x)^{ℓ−β−1} ∂ˡ[(1 + x)^{β+1}(1 − x)^β]`, has the factors of the first:
`(1 + x)^{β+1}(1 − x)^β = (1 + |x|²)^β(1 + x)` and `(1 + x)^{ℓ−β−1}(1 − x)^{ℓ−β} = (1 + |x|²)^{ℓ−β−1}(1 − x)
= (1 + |x|²)^{ℓ−β}(1 + x)^{−1}`, `x ≠ 0`. -/
theorem formula_7 {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) (β : ℝ) (ℓ : ℕ) :
    jacobiWeightC m (β + 1) β x = (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) • (cliffordC m 1 + cliffordVecCL m x) ∧
      jacobiWeightC m (ℓ - β - 1) (ℓ - β) x =
        (((1 + ‖x‖ ^ 2) ^ (ℓ - β - 1) : ℝ) : ℂ) • (cliffordC m 1 - cliffordVecCL m x) :=
  ⟨jacobiWeightC_succ_self hx β, jacobiWeightC_pred_self hx (ℓ - β)⟩

/-- **[BDeSS06d, Theorem 4.2]**, p. 193: for `ℓ < t < (−2β − m)/2`,
`∫ J†_{ℓ,β+ℓ}(x) J_{t,β+t}(x) (1 + x)(1 + |x|²)^β dV(x) = 0`, `m ≥ 2`. -/
theorem theorem_4_2 {m : ℕ} (hm : 2 ≤ m) {ℓ t : ℕ} (hℓt : ℓ < t) {β : ℝ} (hβ : 2 * (t : ℝ) < -2 * β - m) :
    cliffordIntegral (fun x => cliffordConj (cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x) *
      cliffordConj (cliffordJacobiVec m 0 (β + ℓ) ℓ x) *
        cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β x) = 0 :=
  cliffordIntegral_jacobi_orthogonal hm ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one
    ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one hℓt (by push_cast; linarith)

/-! ## §4.2: the Clifford–Jacobi wavelets (pp. 193–194) -/

/-- **[BDeSS06d, §4.2]**, p. 193: for `0 < t < (−2β − m)/2` the wavelets have zero momentum,
`∫ J_{t,β+t}(x)(1 + x)(1 + |x|²)^β dV(x) = 0`, `m ≥ 2`. -/
theorem section_4_2_zero_momentum {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : (t : ℝ) < (-2 * β - m) / 2) :
    cliffordIntegral (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β) = 0 :=
  cliffordIntegral_cliffordJacobiWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht (by push_cast; linarith)

/-- **[BDeSS06d, §4.2]**, p. 193: the Clifford–Jacobi wavelets `ψ_{t,β} = J_{t,β+t}(1 + x)(1 + |x|²)^β` are
`L¹ ∩ L²`-functions, `0 < t < (−2β − m)/2`, `m ≥ 2`. -/
theorem section_4_2_integrable {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    Integrable (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) ∧
      MemLp (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) 2 :=
  integrable_cliffordJacobiWaveletC hm ofClifford_one_mem_homogeneousCliffordSubmodule ht (by push_cast; linarith)

/-- **[BDeSS06d, §4.2]**, p. 193: `ψ_{t,β}(x) = (−1)ᵗ ∂ᵗ((1 + x)(1 + |x|²)^{β+t})`. -/
theorem section_4_2_wavelet {m : ℕ} (t : ℕ) (β : ℝ) (x : EuclideanPoint m) :
    cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β x = (-1 : ℝ) ^ t •
      smoothDirac^[t] (fun y => gegenbauerWeight (β + t) y • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
        cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y)) x :=
  cliffordJacobiWavelet_eq ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one t β x

/-- **[BDeSS06d, §4.2]**, p. 193: the condition `0 < t < (−2β − m)/2` forces `β < −m/2`. -/
theorem section_4_2_beta {m t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : (t : ℝ) < (-2 * β - m) / 2) : β < -(m : ℝ) / 2 := by
  have : (0 : ℝ) < t := by exact_mod_cast ht
  linarith

/-- **[BDeSS06d, §4.2]**, p. 193: the Clifford–Jacobi wavelets are `Spin(m)`-invariant, `s ψ_{t,β}(s̄ x s) s̄ = ψ_{t,β}(x)`. -/
theorem section_4_2_spin {m : ℕ} (t : ℕ) (β : ℝ) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinRotate s (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) =
      cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β) :=
  cliffordSpinRotate_cliffordJacobiWavelet_radial t β s

/-- **[BDeSS06d, Proposition 4.3]**, p. 193: if `2β < −m − t − 1`, `∫ xʲ ψ_{t,β}(x) dV(x) = 0` for
`0 ≤ j < −m − t − 2β − 1` and `j < t`, `m ≥ 2`, `0 < t < (−2β − m)/2`. -/
theorem proposition_4_3 {m : ℕ} (hm : 2 ≤ m) {j t : ℕ} (hjt : j < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    (hj : (j : ℝ) < -m - t - 2 * β - 1) :
    cliffordIntegral (fun x => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j *
      cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordJacobiWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one hjt (by push_cast; linarith) (by push_cast; linarith)

/-- **[BDeSS06d, (4.1)]**, p. 194: `𝓕[ψ_{t,β}](ξ) = (−i)ᵗ 2^{β+t+1}/Γ(−β − t) |ξ|^{−m/2−β−t−1} ξᵗ (|ξ| K_ν(|ξ|) − i
K_{ν+1}(|ξ|) ξ)`, `ν = m/2 + β + t`, in the unnormalized transform `ψ̂ = (2π)^{m/2} 𝓕[ψ]`, for `ξ ≠ 0`,
`0 < t < (−2β − m)/2`, `m ≥ 2`. -/
theorem formula_4_1 {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u =
      ((-Complex.I) ^ (t + 0) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - β - t - (0 : ℕ)) : ℝ) : ℂ)) •
        ((macdonaldK (m / 2 + β + t + (0 : ℕ)) ‖u‖ : ℂ) •
            cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t *
              cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) (WithLp.ofLp u)) -
          (Complex.I * (macdonaldK (m / 2 + β + t + (0 : ℕ) + 1) ‖u‖ / ‖u‖ : ℝ)) •
            cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ t *
              CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) *
                cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) (WithLp.ofLp u))) :=
  cliffordHat_cliffordJacobiWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one
    ht (by push_cast; linarith) hu

/-! ## §4.3: the Clifford–Jacobi CWT (pp. 194–196) -/

/-- **[BDeSS06d, (4.2)]**, p. 194: `𝓕[ψ](ξ) 𝓕[ψ](ξ)† = c² |ξ|^{−m−2β}(K_ν² + K_{ν+1}²) − 2i c² |ξ|^{−m−2β} K_{ν+1}K_ν ξ/|ξ|`,
`c = 2^{β+t+1}/Γ(−β − t)`, `ν = m/2 + β + t`, with `𝓕 = (2π)^{−m/2} ̂`, `ξ ≠ 0`. -/
theorem formula_4_2 {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    (((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)) =
      (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
          (macdonaldK (m / 2 + β + t) ‖u‖ ^ 2 + macdonaldK (m / 2 + β + t + 1) ‖u‖ ^ 2) : ℝ) : ℂ) • cliffordC m 1 -
        (2 * Complex.I * (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
          macdonaldK (m / 2 + β + t + 1) ‖u‖ * macdonaldK (m / 2 + β + t) ‖u‖ / ‖u‖ : ℝ) : ℂ)) •
          cliffordVecCL m u :=
  cliffordHat_mul_dagger_cliffordJacobiWavelet hm ht htβ hu

/-- **[BDeSS06d, §4.3]**, p. 194: `𝓕[ψ](ξ) 𝓕[ψ](ξ)†` is not radially symmetric: its values at `ξ` and `−ξ` differ,
`ξ ≠ 0`. -/
theorem section_4_3_not_radial {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)) ≠
      cliffordCoordMul (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (-u))
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (-u))) :=
  cliffordHat_mul_dagger_cliffordJacobiWavelet_neg_ne hm ht htβ hu

/-- **[BDeSS06d, §4.3]**, p. 194: the Clifford–Jacobi wavelets do not satisfy the mother wavelet conditions of
the paper's reference [5] (Brackx–De Schepper–Sommen, ICAM Hanoi 2004): `𝓕[ψ] 𝓕[ψ]†` is not real valued. -/
theorem section_4_3_not_admissible {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    ¬ ∀ u : EuclideanSpace ℝ (Fin m), ∃ r : ℝ, cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)) =
          (r : ℂ) • cliffordC m 1 :=
  not_forall_cliffordHat_mul_dagger_real hm ht htβ

/-- **[BDeSS06d, §4.3]**, p. 194: the half transforms are the inner products `F^±(a, b) = ⟨ψ^{a,b}, f^±⟩`, with the
frequency form (4.3) as the definition of `F^±`, `a > 0`. -/
theorem section_4_3_half_cwt {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    (σ : ℝ) (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β))
      (hardyPart m σ f) a b = jacobiHalfCWT m σ t β f a b :=
  cliffordWaveletTransform_hardyPart hm ht htβ σ f ha b

/-- **[BDeSS06d, §4.3]**, p. 195: the substitution `ξ = (r/a)η`,
`∫₀^∞ G(aξ) da/a = ∫₀^∞ G(rη) dr/r`, `ξ ≠ 0`. -/
theorem section_4_3_substitution {m : ℕ} (G : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    ∫ a in Ioi (0 : ℝ), a⁻¹ • G (a • ξ) = ∫ r in Ioi (0 : ℝ), r⁻¹ • G (r • (‖ξ‖⁻¹ • ξ)) :=
  integral_Ioi_inv_smul_comp_smul G hξ

/-- **[BDeSS06d, §4.3]**, p. 195: `∫₀^∞ 𝓕[ψ](aξ) 𝓕[ψ](aξ)† da/a = c₁ + c₂ η`, `η = ξ/|ξ|`, `ξ ≠ 0`. -/
theorem section_4_3_c1_c2 {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    ∫ a in Ioi (0 : ℝ), (a⁻¹ * ((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))) =
      jacobiC1 m t β • cliffordC m 1 + jacobiC2 m t β • cliffordVecCL m (‖ξ‖⁻¹ • ξ) :=
  integral_cliffordHat_mul_dagger_cliffordJacobiWavelet hm ht htβ hξ

/-- **[BDeSS06d, §4.3]**, p. 195: `c₁` and `c₂` are finite: their integrands are integrable on `(0, ∞)` for
`0 < t < (−2β − m)/2`, `m ≥ 2`. -/
theorem section_4_3_finite {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) :
    (IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t) r ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + 1) r ^ 2) (Ioi 0)) ∧
    IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) *
      (macdonaldK (m / 2 + β + t + 1) r * macdonaldK (m / 2 + β + t) r)) (Ioi 0) :=
  ⟨integrableOn_rpow_mul_macdonaldK_mul hm ht htβ, integrableOn_rpow_mul_macdonaldK_mul_macdonaldK hm ht htβ⟩

/-- **[BDeSS06d, §4.3]**, p. 195: `K_ν(x) ≈ π/(2 sin(π|ν|)) (1/(−|ν|)!) (2/x)^{|ν|}` for `x → 0`, `|ν| ∉ ℤ`. -/
theorem section_4_3_macdonald_zero {ν : ℝ} (hν : ∀ n : ℤ, |ν| ≠ n) :
    Tendsto (fun x => macdonaldK ν x / (π / (2 * Real.sin (π * |ν|)) * (1 / Gamma (1 - |ν|)) *
      (2 / x) ^ |ν|)) (𝓝[>] 0) (𝓝 1) :=
  tendsto_macdonaldK_div_zero_sin hν

/-- **[BDeSS06d, §4.3]**, p. 195: for every `ν ≠ 0`, `K_ν(x) ≈ Γ(|ν|)/2 (2/x)^{|ν|}` for `x → 0`. -/
theorem section_4_3_macdonald_zero_gamma {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto (fun x => macdonaldK ν x / (Gamma |ν| / 2 * (2 / x) ^ |ν|)) (𝓝[>] 0) (𝓝 1) :=
  tendsto_macdonaldK_div_zero hν

/-- **[BDeSS06d, §4.3]**, p. 196: `K_ν(x) ≈ (π/(2x))^{1/2} e^{−x}` for `x → ∞`. -/
theorem section_4_3_macdonald_infinity (ν : ℝ) :
    Tendsto (fun x => macdonaldK ν x / ((π / (2 * x)) ^ (1 / 2 : ℝ) * Real.exp (-x))) atTop (𝓝 1) :=
  tendsto_macdonaldK_div_atTop ν

/-- **[BDeSS06d, §4.3]**, p. 196: `η 𝓕[g^±](ξ) = ∓i 𝓕[g^±](ξ)`: `η P^σ(ξ) y = −σi P^σ(ξ) y`, `ξ ≠ 0`, `σ = ±1`. -/
theorem section_4_3_eta {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (y : CliffordCoordVec m) :
    cliffordCoordMul (cliffordVecCL m (‖ξ‖⁻¹ • ξ)) (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y) =
      (-σ * Complex.I) • cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y :=
  cliffordCoordMul_unit_heavisideC hξ hσ y

/-- **[BDeSS06d, (4.4)]**, p. 196: `∫_{ℝᵐ} ∫₀^∞ F^±(a, b)† G^±(a, b) da/a^{m+1} dV(b) = C^± ⟨f^±, g^±⟩`, for Schwartz
`f`, `g`, `σ = ±1`. -/
theorem formula_4_4 {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (jacobiHalfCWT m σ t β f a b) (jacobiHalfCWT m σ t β g a b) =
      jacobiAdmissibility m σ t β • ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x) :=
  integral_integral_jacobiHalfCWT_pairing hm ht htβ hσ f g

/-- **[BDeSS06d, §4.3]**, p. 196: `C^± = (2π)^m (c₁ ∓ ic₂)`. -/
theorem section_4_3_constant {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (jacobiAdmissibility m σ t β : ℂ) = (2 * π) ^ m * (jacobiC1 m t β - σ * Complex.I * jacobiC2 m t β) :=
  jacobiAdmissibility_eq_c hm ht htβ hσ

/-- **[BDeSS06d, §4.3]**, p. 196: the Parseval formulas `[F^±, G^±] = ⟨f^±, g^±⟩`, for Schwartz signals and
`C^± ≠ 0` (see `section_4_3_isometry_printed`). -/
theorem section_4_3_parseval {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hC : jacobiAdmissibility m σ t β ≠ 0)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (jacobiAdmissibility m σ t β) (jacobiHalfCWT m σ t β f) (jacobiHalfCWT m σ t β g) =
      ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x) :=
  cliffordWaveletBracket_jacobiHalfCWT hm ht htβ hσ hC f g

/-- **[BDeSS06d, §4.3]**, p. 196: the constant `C⁻` of `H²(ℝᵐ)^⊥` is positive, so `T⁻` is an isometry. -/
theorem section_4_3_constant_neg_pos {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) : 0 < jacobiAdmissibility m (-1) t β :=
  jacobiAdmissibility_neg_pos hm ht htβ

/-- **[BDeSS06d, §4.3]**, p. 196: the complete transform is the sum of the half transforms,
`T[f] = F⁺ + F⁻`, for Schwartz `f` and `a > 0`. -/
theorem section_4_3_complete {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) f a b =
      jacobiHalfCWT m 1 t β f a b + jacobiHalfCWT m (-1) t β f a b :=
  cliffordWaveletTransform_eq_jacobiHalfCWT_add hm ht htβ f ha b

/-! ## Remark 4.4: the generalized Clifford–Jacobi wavelets (p. 197) -/

/-- **[BDeSS06d, Remark 4.4]**, p. 197: the CK extension of `G(x) = (1 + x)(1 + |x|²)^β P_k(x)`, `P_k` inner
spherical monogenic of order `k`, with `G*(x₀, x) = ∑ₗ x₀ˡ/ℓ! (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β,k}(x) P_k(x)`. -/
theorem remark_4_4_ck_extension {m k : ℕ} (hm : m ≠ 0) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (β : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = gegenbauerWeight β x • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
          cliffordPolynomialRealize m P x)) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • euclideanCliffordCoordinateEquiv m
              (gegenbauerWeight (β - ℓ) x • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
                cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m P x)))
            (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  exists_jacobi_ckExtension hm hP hPm β

/-- **[BDeSS06d, Remark 4.4]**, p. 197: the generalized Clifford–Jacobi wavelets
`ψ_{t,β,k} = (1 + |x|²)^β (1 + x) J_{t,β+t,k} P_k = (−1)ᵗ ∂ᵗ((1 + |x|²)^{β+t} (1 + x) P_k)`. -/
theorem remark_4_4_wavelet {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (t : ℕ) (β : ℝ) (x : EuclideanPoint m) :
    cliffordJacobiWavelet m P k t β x = (-1 : ℝ) ^ t •
      smoothDirac^[t] (fun y => gegenbauerWeight (β + t) y • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
        cliffordPolynomialRealize m P y)) x :=
  cliffordJacobiWavelet_eq hP hPm t β x

/-- **[BDeSS06d, Remark 4.4]**, p. 197: the generalized wavelets are not `Spin(m)`-invariant: for `m = 2`, `k = 1`,
`P₁ = x₂ + x₁e₁e₂`, `t = 1`, `β = −3` and `s = e₁e₂`, `s ψ(s̄ x s) s̄ ≠ ψ(x)`. -/
theorem remark_4_4_not_invariant :
    cliffordSpinRotate spinE12 (cliffordCFun (cliffordJacobiWavelet 2 (planeVarPolynomial 0 1) 1 1 (-3))) ≠
      cliffordCFun (cliffordJacobiWavelet 2 (planeVarPolynomial 0 1) 1 1 (-3)) :=
  cliffordSpinRotate_cliffordJacobiWavelet_planeVar_ne

/-! ## Remark 5.2 of the preprint: the wavelets `ψ_{t,1,β}` (preprint only, pp. 27–28) -/

/-- **[BDeSS06d, Remark 5.2]** (preprint only, p. 27): `ψ_{t,1,β}(x) = (−1)ᵗ ∂ᵗ(x(1 + |x|²)^{β+t})` and
`ψ_{t,β} = ψ^G_{t,β} + ψ_{t,1,β}` (`ψ^G` the Clifford–Gegenbauer wavelet of [BDeSS04b]), `β + t + 1 ≠ 0`. -/
theorem remark_5_2_wavelet {m : ℕ} (t : ℕ) {β : ℝ} (hβ : β + t + 1 ≠ 0) (x : EuclideanPoint m) :
    cliffordJacobiVectorWavelet m t β x =
        (-1 : ℝ) ^ t • smoothDirac^[t] (fun y => gegenbauerWeight (β + t) y • CliffordAlgebra.ι (euclideanQuadraticForm m) y) x ∧
      cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β x =
        cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t β x + cliffordJacobiVectorWavelet m t β x :=
  ⟨cliffordJacobiVectorWavelet_eq t hβ x, cliffordJacobiWavelet_radial_eq_add t hβ x⟩

/-- **[BDeSS06d, Remark 5.2]** (preprint only, p. 27): `ψ_{t,1,β}` is `Spin(m)`-invariant and lies in `L¹ ∩ L²`,
`0 < t < (−2β − m)/2`. -/
theorem remark_5_2_spin_integrable {m : ℕ} {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) :
    (∀ s : spinGroup (euclideanQuadraticForm m), cliffordSpinRotate s (cliffordCFun (cliffordJacobiVectorWavelet m t β)) =
      cliffordCFun (cliffordJacobiVectorWavelet m t β)) ∧
      Integrable (cliffordCFun (cliffordJacobiVectorWavelet m t β)) ∧
        MemLp (cliffordCFun (cliffordJacobiVectorWavelet m t β)) 2 :=
  ⟨cliffordSpinRotate_cliffordJacobiVectorWavelet t β, integrable_cliffordJacobiVectorWaveletC ht htβ⟩

/-- **[BDeSS06d, Remark 5.2]** (preprint only, p. 27): `𝓕[ψ_{t,1,β}](u) = (−i)^{t+1} 2^{β+t+1}/Γ(−β − t)
|u|^{−m/2−β−t−1} K_{m/2+β+t+1}(|u|) u^{t+1}`, for the unnormalized `̂ = (2π)^{m/2}𝓕`, `u ≠ 0`. -/
theorem remark_5_2_fourier {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u =
      ((-Complex.I) ^ (t + 1) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - β - t - 1) * macdonaldK (m / 2 + β + t + 1) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ (t + 1)) :=
  cliffordHat_cliffordJacobiVectorWavelet hm ht htβ hu

/-- **[BDeSS06d, Remark 5.2]** (preprint only, p. 27): `𝓕[ψ](u) 𝓕[ψ](u)† = (2^{β+t+1}/Γ(−β − t))² |u|^{−m−2β}
K_{m/2+β+t+1}(|u|)²`, with `𝓕 = (2π)^{−m/2} ̂`, `u ≠ 0`. -/
theorem remark_5_2_fourier_square {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    (((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul (cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u)) =
      (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
        macdonaldK (m / 2 + β + t + 1) ‖u‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 :=
  cliffordHat_mul_dagger_cliffordJacobiVectorWavelet hm ht htβ hu

/-- **[BDeSS06d, Remark 5.2]** (preprint only, p. 28): the admissibility constant
`C_{t,1,β} = (2π)^m/A_m ∫ 𝓕ψ 𝓕ψ†/|ξ|ᵐ dV(ξ) = (2π)^m 2^{2β+2t+2}/Γ(−β − t)² ∫₀^∞ ρ^{−m−2β−1} K_{m/2+β+t+1}(ρ)² dρ`,
finite and positive. -/
theorem remark_5_2_constant {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) :
    (jacobiVectorAdmissibility m t β : ℂ) • cliffordC m 1 = ((2 * π) ^ m / sphereArea m : ℝ) •
        ∫ u : EuclideanSpace ℝ (Fin m), (‖u‖ ^ m)⁻¹ • ((((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul
          (cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u)
          (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u))) ∧
      jacobiVectorAdmissibility m t β = (2 * π) ^ m * 2 ^ (2 * β + 2 * t + 2) / Gamma (-β - t) ^ 2 *
        ∫ ρ in Ioi (0 : ℝ), ρ ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + 1) ρ ^ 2 ∧
      IntegrableOn (fun ρ => ρ ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + 1) ρ ^ 2) (Ioi 0) ∧
      0 < jacobiVectorAdmissibility m t β :=
  ⟨jacobiVectorAdmissibility_eq_integral hm ht htβ, jacobiVectorAdmissibility_eq hm ht htβ,
    integrableOn_jacobiVectorAdmissibility hm ht htβ, jacobiVectorAdmissibility_pos hm ht htβ⟩

/-- **[BDeSS06d, Remark 5.2]** (preprint only, p. 28): the CWT `T_{t,1,β}[f](a, b) = ⟨ψ^{a,b}_{t,1,β}, f⟩` is an
isometry: `∫∫ F†G da/a^{m+1} dV(b) = C_{t,1,β} ⟨f, g⟩` and `[F, G] = ⟨f, g⟩`, for Schwartz signals. -/
theorem remark_5_2_parseval {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordPairingC m (jacobiVectorCWT m t β f a b) (jacobiVectorCWT m t β g a b) =
        jacobiVectorAdmissibility m t β • ∫ x, cliffordPairingC m (f x) (g x) ∧
      cliffordWaveletBracket (jacobiVectorAdmissibility m t β) (jacobiVectorCWT m t β f)
        (jacobiVectorCWT m t β g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  ⟨integral_integral_jacobiVectorCWT_pairing hm ht htβ f g, cliffordWaveletBracket_jacobiVectorCWT hm ht htβ f g⟩

/-! ## §6 of the preprint: the generalized Clifford–Jacobi CWT with rotations (preprint only, pp. 29–39) -/

/-- **[BDeSS06d, (18)]** (preprint only, p. 29): the recurrence relation of the generalized special Clifford–Jacobi
polynomials, `J_{ℓ+1,β,k}(x) P_k(x) = 2(ℓ − β) x J_{ℓ,β,k}(x) P_k(x) + (x − 1) ∂(J_{ℓ,β,k}(x)(1 + x) P_k(x))`,
`P_k` inner spherical monogenic of order `k`. -/
theorem formula_18 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (β : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordJacobiVec m k β (ℓ + 1) x * cliffordPolynomialRealize m P x =
      (2 * ((ℓ : ℝ) - β)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordJacobiVec m k β ℓ x *
        cliffordPolynomialRealize m P x) +
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x - 1) *
          smoothDirac (fun y => cliffordJacobiVec m k β ℓ y * (1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
            cliffordPolynomialRealize m P y) x :=
  cliffordJacobiVec_mul_succ hP hPm β ℓ x

/-- **[BDeSS06d, §6.1]** (preprint only, p. 29): `J_{1,β,k}(x) = 2k + m − (2k + m + 2β)x`, in the vector variable
(`J_{ℓ,β,k}` is `jacobiVector (m + 2k) β ℓ`, `cliffordJacobiVec`). -/
theorem preprint_section_6_1_J1 (m k : ℕ) (β : ℝ) :
    jacobiVector ((m : ℝ) + 2 * k) β 1 = C (2 * (k : ℝ) + m) - C (2 * k + m + 2 * β) * X := by
  rw [jacobiVector_one]; congr 1 <;> congr 1 <;> [ring; (congr 1; ring)]

/-- **[BDeSS06d, §6.1]** (preprint only, p. 29): `J_{2,β,k}(x) = −2β(2k + m) − 4βx + 2β(2k + m + 2β)x²`, in the
vector variable. -/
theorem preprint_section_6_1_J2 (m k : ℕ) (β : ℝ) :
    jacobiVector ((m : ℝ) + 2 * k) β 2 =
      C (-2 * β * (2 * k + m)) - C (4 * β) * X + C (2 * β * (2 * k + m + 2 * β)) * X ^ 2 := by
  rw [jacobiVector_two]; congr 3 <;> ring

/-- **[BDeSS06d, §6.1]** (preprint only, p. 30): the generalized special Clifford–Jacobi polynomials do not depend
on the choice of `P_k`, only on its order `k`: one real polynomial `j` in the vector variable has
`(−1)ˡ (1 + |x|²)^{ℓ−β} ∂ˡ((1 + |x|²)^β (1 + x) P_k(x)) = (1 + x) j(x) P_k(x)` for every inner spherical monogenic
`P_k` of order `k`. -/
theorem preprint_section_6_1_independent (m k : ℕ) (β : ℝ) (ℓ : ℕ) :
    ∃ j : ℝ[X], ∀ P : CliffordPolynomial m, P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ x, ((-1) ^ ℓ * gegenbauerWeight (ℓ - β) x) •
        smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
          cliffordPolynomialRealize m P y)) x =
          (1 + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
            Polynomial.aeval (CliffordAlgebra.ι (euclideanQuadraticForm m) x) j * cliffordPolynomialRealize m P x :=
  exists_jacobi_independent k β ℓ

/-- **[BDeSS06d, §6.1]** (preprint only, p. 30): the Rodrigues formula
`J_{ℓ,β,k}(x) P_k(x) = (−1)ˡ (1 + |x|²)^{ℓ−β} (1 + x)^{−1} ∂ˡ((1 + |x|²)^β (1 + x) P_k(x))`,
`(1 + x)^{−1} = (1 + |x|²)^{−1}(1 − x)`; its second line has the factors of the first by `formula_7`. -/
theorem preprint_section_6_1_rodrigues {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (β : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m P x =
      ((-1 : ℝ) ^ ℓ * gegenbauerWeight (ℓ - β) x) • (((1 + euclideanNormSq x)⁻¹ •
        (1 - CliffordAlgebra.ι (euclideanQuadraticForm m) x)) *
        smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
          cliffordPolynomialRealize m P y)) x) :=
  cliffordJacobiVec_mul_eq_rodrigues hP hPm β ℓ x

/-- **[BDeSS06d, Theorem 6.1]** (preprint only, p. 30): for `ℓ < t < (−2β − m − k₁ − k₂)/2`,
`∫ P_{k₁}†(x) J_{ℓ,β+ℓ,k₁}†(x) (1 + |x|²)^β (1 + x) J_{t,β+t,k₂}(x) P_{k₂}(x) dV(x) = 0`, `m ≥ 2`; the integrand's
last four factors are the generalized wavelet `ψ_{t,k₂,β}`, and `†` on real-coefficient elements is the Clifford
conjugation. -/
theorem theorem_6_1 {m : ℕ} (hm : 2 ≤ m) {k₁ k₂ : ℕ} {P₁ P₂ : CliffordPolynomial m}
    (hP₁ : P₁ ∈ homogeneousCliffordSubmodule m k₁) (hP₁m : PolynomialMonogenic P₁)
    (hP₂ : P₂ ∈ homogeneousCliffordSubmodule m k₂) (hP₂m : PolynomialMonogenic P₂) {ℓ t : ℕ} (hℓt : ℓ < t)
    {β : ℝ} (hβ : 2 * (t : ℝ) < -2 * β - m - k₁ - k₂) :
    cliffordIntegral (fun x => cliffordConj (cliffordPolynomialRealize m P₁ x) *
      cliffordConj (cliffordJacobiVec m k₁ (β + ℓ) ℓ x) * cliffordJacobiWavelet m P₂ k₂ t β x) = 0 :=
  cliffordIntegral_jacobi_orthogonal hm hP₁ hP₁m hP₂ hP₂m hℓt hβ

/-- **[BDeSS06d, §6.2]** (preprint only, p. 32): for `0 < t < (−2β − m − k)/2` the generalized Clifford–Jacobi
wavelets have zero momentum, `∫ (1 + |x|²)^β (1 + x) J_{t,β+t,k}(x) P_k(x) dV(x) = 0`, `m ≥ 2`. -/
theorem preprint_section_6_2_zero_momentum {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : (t : ℝ) < (-2 * β - m - k) / 2) :
    cliffordIntegral (cliffordJacobiWavelet m P k t β) = 0 :=
  cliffordIntegral_cliffordJacobiWavelet hm hP hPm ht htβ

/-- **[BDeSS06d, §6.2]** (preprint only, p. 32): the generalized Clifford–Jacobi wavelets `ψ_{t,k,β}` are
`L¹ ∩ L²`-functions, `0 < t < (−2β − m − k)/2`, `m ≥ 2`. -/
theorem preprint_section_6_2_integrable {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k) :
    Integrable (cliffordCFun (cliffordJacobiWavelet m P k t β)) ∧
      MemLp (cliffordCFun (cliffordJacobiWavelet m P k t β)) 2 :=
  integrable_cliffordJacobiWaveletC hm hP ht htβ

/-- **[BDeSS06d, §6.2]** (preprint only, p. 32): the condition `0 < t < (−2β − m − k)/2` forces `β < −m/2`. -/
theorem preprint_section_6_2_beta {m k t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : (t : ℝ) < (-2 * β - m - k) / 2) :
    β < -(m : ℝ) / 2 := by
  have : (0 : ℝ) < t := by exact_mod_cast ht
  have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith

/-- **[BDeSS06d, Proposition 6.1]** (preprint only, p. 32): if `2β < −m − t − k − 1`, the generalized
Clifford–Jacobi wavelet has vanishing moments, `∫ xʲ ψ_{t,k,β}(x) dV(x) = 0` for `0 ≤ j < −m − t − 2β − k − 1` and
`j < t`, `0 < t < (−2β − m − k)/2`, `m ≥ 2`. -/
theorem proposition_6_1 {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) {j t : ℕ} (hjt : j < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    (hj : (j : ℝ) < -m - t - 2 * β - k - 1) :
    cliffordIntegral (fun x => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j * cliffordJacobiWavelet m P k t β x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordJacobiWavelet hm hP hPm hjt htβ hj

/-- **[BDeSS06d, Lemma 6.1]** (preprint only, pp. 33–35): `𝓕[ψ_{t,β,k}](u) = (φ⁺(|u|)P⁺ + φ⁻(|u|)P⁻) P_k(u/|u|)`, with
`φ^σ(r) = (−i)^{t+k}(2π)^{m/2}2^{β+t+1}/Γ(−β − t) r^{−m/2−β−t}(−σir)^t(K_ν(r) − σK_{ν+1}(r)) r^k`,
`ν = m/2 + β + t + k`, `u ≠ 0`. -/
theorem lemma_6_1 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) u =
      cliffordCoordMul (axialC m (jacobiSpinHatSymbol m 1 k t β ‖u‖) (jacobiSpinHatSymbol m (-1) k t β ‖u‖) u)
        (cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖u‖⁻¹ • u)))) :=
  cliffordHat_cliffordJacobiWavelet_axial hm hP hPm ht htβ hu

/-- **[BDeSS06d, proof of Lemma 6.1]** (preprint only, pp. 33–35): the two Fourier transforms
`𝓕[(1 + |x|²)^γ P_k]` and `𝓕[(1 + |x|²)^γ x P_k]`, for `(m + k + 1)/2 < −γ` (where the second is integrable). -/
theorem lemma_6_1_pieces {m : ℕ} (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {γ : ℝ}
    (h : ((m : ℝ) + k + 1) / 2 < -γ) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    cliffordHat (fun x : EuclideanSpace ℝ (Fin m) => (1 + ‖x‖ ^ 2) ^ γ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) u =
        ((-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (γ + 1) / Gamma (-γ) * ‖u‖ ^ (-γ - m / 2 - k) *
          macdonaldK (k + m / 2 + γ) ‖u‖ : ℝ) : ℂ)) • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u)) ∧
      cliffordHat (fun x : EuclideanSpace ℝ (Fin m) => (1 + ‖x‖ ^ 2) ^ γ •
          cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) * cliffordPolynomialRealize m P (WithLp.ofLp x))) u =
        ((-Complex.I) ^ (k + 1) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (γ + 1) / Gamma (-γ) *
          ‖u‖ ^ (-γ - m / 2 - k - 1) * macdonaldK (k + m / 2 + γ + 1) ‖u‖ : ℝ) : ℂ)) •
          cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) * cliffordPolynomialRealize m P (WithLp.ofLp u)) :=
  ⟨cliffordHat_one_add_sq_rpow_smul_realize hm hP hPm (by linarith) hu,
    cliffordHat_one_add_sq_rpow_smul_vec_realize hm hP hPm h hu⟩

/-- **[BDeSS06d, §6.3]** (preprint only, p. 36): the Fourier transform of the rotated family,
`𝓕[ψ^{a,b,s}](ξ) = a^{m/2} e^{−i⟨ξ, b⟩} s 𝓕[ψ](a s̄ξs) s̄`. -/
theorem section_6_3_family {m : ℕ} (P : CliffordPolynomial m) (k t : ℕ) (β : ℝ) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m))
    (s : spinGroup (euclideanQuadraticForm m)) (ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (cliffordSpinWaveletFamily (cliffordCFun (cliffordJacobiWavelet m P k t β)) a b s) ξ =
      Complex.exp (-(Complex.I * ⟪ξ, b⟫)) • ((a ^ ((m : ℝ) / 2)) •
        cliffordSpinConj s (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β))
          (a • (spinSandwich s).symm ξ))) :=
  cliffordHat_cliffordSpinWaveletFamily_cliffordJacobiWavelet P k t β ha b s ξ

/-- **[BDeSS06d, (25)]** (preprint only, p. 36): the half transforms `F^±(a, b, s) = ⟨ψ^{a,b,s}, f^±⟩` in their
frequency form `a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} (s ψ̂(a s̄ξs) s̄)† P^±(ξ) f̂(ξ) dξ`, and `T[f] = F⁺ + F⁻`. -/
theorem formula_25 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k) (σ : ℝ) (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m))
    (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (cliffordCFun (cliffordJacobiWavelet m P k t β)) (hardyPart m σ f) a b s =
        jacobiSpinHalfCWT m P k σ t β f a b s ∧
      cliffordSpinWaveletTransform (cliffordCFun (cliffordJacobiWavelet m P k t β)) f a b s =
        jacobiSpinHalfCWT m P k 1 t β f a b s + jacobiSpinHalfCWT m P k (-1) t β f a b s :=
  ⟨cliffordSpinWaveletTransform_hardyPart_jacobi hm hP ht htβ σ f ha b s,
    cliffordSpinWaveletTransform_eq_jacobiSpinHalfCWT_add hm hP ht htβ f ha b s⟩

/-- **[BDeSS06d, (27)]** (preprint only, p. 38): for `P_kP̄_k` scalar and `|η| = 1`,
`∫_{Spin(m)} ∫₀^∞ s 𝓕ψ(r s̄ηs) 𝓕ψ(r s̄ηs)† s̄ dr/r ds = c₁ + c₂η`, `𝓕 = (2π)^{−m/2} ̂`. -/
theorem formula_27 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k) (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) :
    ∫ s, (∫ r in Ioi (0 : ℝ), (r⁻¹ * ((2 * π) ^ m)⁻¹) • cliffordSpinConj s (cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) (r • (spinSandwich s).symm η))
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β))
          (r • (spinSandwich s).symm η))))) ∂spinHaar m =
      jacobiSpinC1 m P k t β • cliffordC m 1 + jacobiSpinC2 m P k t β • cliffordVecCL m η :=
  integral_spinHaar_cliffordHat_mul_dagger_cliffordJacobiWavelet hm hP hPm ht htβ hPP hη

/-- **[BDeSS06d, §6.3]** (preprint only, pp. 38–39): the constants `C^± = (2π)^m (c₁ ∓ ic₂)
= (2π)^m (2^{β+t+1}/Γ(−β − t))² ∫₀^∞ r^{−2β−m−1}(K_ν² + K_{ν+1}² ∓ 2K_νK_{ν+1}) dr ∫_{S^{m−1}} |P_k|² dS`,
`ν = m/2 + β + t + k`, finite (`spinHaar` has total mass `A_m`, so the passage from `Spin(m)` to `S^{m−1}` is
exact). -/
theorem section_6_3_constant {m : ℕ} {k t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : CliffordPolynomial m) :
    (jacobiSpinAdmissibility m P k σ t β : ℂ) =
        (2 * π) ^ m * (jacobiSpinC1 m P k t β - σ * Complex.I * jacobiSpinC2 m P k t β) ∧
      jacobiSpinAdmissibility m P k σ t β = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
        (∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) * (macdonaldK (m / 2 + β + t + k) r ^ 2 +
          macdonaldK (m / 2 + β + t + k + 1) r ^ 2 -
            σ * (2 * macdonaldK (m / 2 + β + t + k + 1) r * macdonaldK (m / 2 + β + t + k) r))) *
        ∫ y : unitSphere m, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (y : EuclideanSpace ℝ (Fin m))))‖ ^ 2
          ∂sphereMeasure m ∧
      IntegrableOn (fun r => ‖jacobiSpinHatSymbol m σ k t β r‖ ^ 2 / r) (Ioi 0) :=
  ⟨jacobiSpinAdmissibility_eq_c ht htβ hσ P, jacobiSpinAdmissibility_eq hσ P k t β,
    integrableOn_jacobiSpinAdmissibility ht htβ hσ⟩

/-- **[BDeSS06d, §6.3]** (preprint only, p. 39): for `P_kP̄_k` scalar and Schwartz `f`, `g`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F^±(a, b, s)† G^±(a, b, s) da/a^{m+1} dV(b) ds = C^± ⟨f^±, g^±⟩`, and
`[F^±, G^±] = ⟨f^±, g^±⟩` when `C^± ≠ 0`. -/
theorem section_6_3_parseval {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k) (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordPairingC m (jacobiSpinHalfCWT m P k σ t β f a b s) (jacobiSpinHalfCWT m P k σ t β g a b s))
        ∂spinHaar m =
        jacobiSpinAdmissibility m P k σ t β • ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x) ∧
      (jacobiSpinAdmissibility m P k σ t β ≠ 0 →
        cliffordSpinWaveletBracket m (jacobiSpinAdmissibility m P k σ t β) (jacobiSpinHalfCWT m P k σ t β f)
          (jacobiSpinHalfCWT m P k σ t β g) = ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x)) :=
  ⟨integral_integral_integral_jacobiSpinHalfCWT_pairing hm hP hPm ht htβ hPP hσ f g,
    fun hC => cliffordSpinWaveletBracket_jacobiSpinHalfCWT hm hP hPm ht htβ hPP hσ hC f g⟩

/-! ## The preprint's general Clifford–Jacobi polynomials of low degree (preprint only) -/

/-- **[BDeSS06d, §4]** (preprint only, p. 16): `J⁺_{1,α,β}(x) = −(i/2)(1 − m) + i(α − β)x + (−i(α + β) + (i/2)(1 − m))x²`. -/
theorem preprint_J_plus_1 (m : ℕ) (α β : ℝ) :
    jacobiCliffordPlus m α β 1 = C (-(Complex.I / 2) * (1 - m)) + C (Complex.I * (α - β)) * X +
      C (-Complex.I * (α + β) + Complex.I / 2 * (1 - m)) * X ^ 2 :=
  jacobiCliffordPlus_one m α β

/-- **[BDeSS06d, §4]** (preprint only, p. 16): `J⁻_{1,α,β}(x) = −(i/2)(1 − m) + (i/2)(1 − m)x²`. -/
theorem preprint_J_minus_1 (m : ℕ) (α β : ℝ) :
    jacobiCliffordMinus m α β 1 = C (-(Complex.I / 2) * (1 - m)) + C (Complex.I / 2 * (1 - m)) * X ^ 2 :=
  jacobiCliffordMinus_one m α β

/-- **[BDeSS06d, §4]** (preprint only, p. 16): `J⁺_{2,α,β}`. -/
theorem preprint_J_plus_2 (m : ℕ) (α β : ℝ) :
    jacobiCliffordPlus m α β 2 = C (-(1 / 2) * (1 - m : ℂ)) + C ((1 - m) * (α - β) : ℂ) * X +
      C ((-α * (α - 1) - β * (β - 1) + 2 * α * β - (1 - m) * (α + β - 1) : ℝ) : ℂ) * X ^ 2 +
      C ((2 * α * (α - 1) - 2 * β * (β - 1) + (1 - m) * (β - α) : ℝ) : ℂ) * X ^ 3 +
      C ((-α * (α - 1) - β * (β - 1) - 2 * α * β + (1 - m) * (α + β - 1 / 2) : ℝ) : ℂ) * X ^ 4 :=
  jacobiCliffordPlus_two m α β

/-- **[BDeSS06d, §4]** (preprint only, p. 16): `J⁻_{2,α,β}(x) = (1/2)(1 − m) + (m − 1)x² + ((1 − m)/2)x⁴`. -/
theorem preprint_J_minus_2 (m : ℕ) (α β : ℝ) :
    jacobiCliffordMinus m α β 2 = C ((1 / 2) * (1 - m : ℂ)) + C ((m - 1 : ℂ)) * X ^ 2 +
      C (((1 - m) / 2 : ℂ)) * X ^ 4 :=
  jacobiCliffordMinus_two m α β

/-! ## Errata -/

/-- **[BDeSS06d, §1]**, p. 186, the Parseval formula on the line as printed, with `C_ψ = ∫ |ψ̂|²/|u| du`, is false:
for the first Hermite wavelet the integral over `a > 0` is `(C_ψ/2) ⟨f, g⟩`. -/
theorem section_1_parseval_printed :
    ¬ ∀ f g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1),
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet 1 x : ℂ))
        (cliffordWaveletTransform (hermiteWaveletLine 1) f) (cliffordWaveletTransform (hermiteWaveletLine 1) g) =
        ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_hermiteWaveletLine_printed le_rfl

/-- **[BDeSS06d, §2]**, p. 189, as printed: "the Cauchy integral is a linear isomorphism between `L₂(ℝᵐ)` and
`H²(ℝ₊^{m+1})`" is false: some `f ≠ 0` in `L₂(ℝᵐ)` (in `H²(ℝᵐ)^⊥`) has `C[f] = 0` on `x₀ > 0`, `m ≥ 1` (the isomorphism is
`H²(ℝᵐ) ≅ H²(ℝ₊^{m+1})`, `section_2_cauchy_isomorphism`). -/
theorem section_2_cauchy_isomorphism_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cauchyTransformL2 m f q = 0) → f = 0 := fun h => by
  obtain ⟨f, hf, h0⟩ := exists_ne_zero_cauchyTransformL2_eq_zero hm
  exact hf (h f h0)

/-- **[BDeSS06d, §4.1]**, p. 192, the display `∂ˡ((1 + |x|²)^β(1 + x)) = (1 + |x|²)^{β−ℓ}(1 + x)J_{ℓ,β}(x)` as printed
(without `(−1)ˡ`, which the Rodrigues formula of p. 193 has) is false: at `ℓ = 1`, `x = 0` the sides are `−m` and `m`,
`m ≥ 1` (`section_4_1_display`). -/
theorem section_4_1_display_printed {m : ℕ} (hm : 1 ≤ m) (β : ℝ) :
    ¬ ∀ (ℓ : ℕ) (x : EuclideanPoint m),
      smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
          cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y)) x =
        gegenbauerWeight (β - ℓ) x • ((1 + CliffordAlgebra.ι (euclideanQuadraticForm m) x) * cliffordJacobiVec m 0 β ℓ x *
          cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x) :=
  not_forall_iterate_smoothDirac_jacobiWeight_printed hm β

/-- **[BDeSS06d, §4.3]**, p. 196, "the half Clifford–Jacobi CWTs `T^±` are isometries", as printed, is false for
`T⁺`: at `m = 3`, `t = 1`, `β = −3` (so `0 < t < (−2β − m)/2` and `m/2 + β + t = −1/2`) the constant `C⁺` vanishes,
`T⁺ = 0`, and no constant `C ≠ 0` gives `∫∫ (F⁺)† G⁺ da/a^{m+1} dV(b) = C ⟨f⁺, g⁺⟩` for all Schwartz `f`, `g`. -/
theorem section_4_3_isometry_printed :
    ¬ ∃ C : ℝ, C ≠ 0 ∧ ∀ f g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) (CliffordCoordVec 3),
      ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (3 + 1))⁻¹ : ℝ) •
        cliffordPairingC 3 (jacobiHalfCWT 3 1 1 (-3) f a b) (jacobiHalfCWT 3 1 1 (-3) g a b) =
        C • ∫ x, cliffordPairingC 3 (hardyPart 3 1 f x) (hardyPart 3 1 g x) :=
  not_exists_jacobiHalfCWT_pos_isometry

end CliffordAnalysis.BDeSS06d
