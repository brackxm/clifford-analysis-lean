/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CKBoundaryAnalytic
public import CliffordAnalysis.CKSmooth.PyramidCKExtension
public import CliffordAnalysis.CKSmooth.RadonOptimalCKExtension
public import CliffordAnalysis.CKSmooth.SphereCKExtension
public import CliffordAnalysis.CK.ConjugateDiracExtension

/-!
# [BDS84]: Cauchy–Kowalewski theorems in Clifford analysis: a survey

F. Brackx, R. Delanghe and F. Sommen, "Cauchy–Kowalewski theorems in Clifford analysis: a
survey," *Proceedings of the 11th Winter School*, Supplemento ai Rendiconti del Circolo Matematico
di Palermo, Serie II, numero 3, 55–70, 1984.

The survey's numbered results the library proves, each stated as the survey states it and proved
by one declaration of the library.  The setting: `A = Cl_{0,n}`, functions of
`x = (x₀, x⃗) ∈ ℝ × ℝⁿ` (`m = n`), `D = ∂₀ + ∑ eᵢ∂ᵢ` (`smoothCKDirac`), left monogenic functions
`SmoothCKMonogenicOnNhd`, read in coordinates (`ckCoordinates`); the Clifford norm is the
Euclidean norm of the coefficients, `|a|₀ = 2^{n/2}|a|` (`cliffordInnerZero`).

Where the formal statement departs from the survey:

* `m = n`; monogenic functions are `C^∞` by definition, where the survey asks `C¹`;
* §2's `|ab| ≤ 2^{n/2}|a||b|` is the squared form `(ab, ab)₀ ≤ (a, a)₀ (b, b)₀` of
  `|a|₀ = 2^{n/2}|a|`;
* "analytic in `Ω⃗`" is a multiple power series near every point (`HasMultiPowerSeriesAt`);
* Theorem 1 is stated for the bracketed series (2), in the Taylor terms `P_k f` (`ckTaylorTerm`),
  pointwise and uniformly on the compact subsets of the ball, the entire case on those of
  `ℝ^{m+1}`, and for the multiple series (1) on `B(0, (√2 − 1)R)` in the Dirac form of the
  library (`smoothDirac` on `ℝ^{n+1}`, values in `Cl_{0,n+1}`), as absolute convergence;
* Proposition 2 is stated for polynomials, where the series is finite;
* Theorem 3 is stated with the conclusion that the series (3) is monogenic on
  `C_{m+1}(0, 2^{−m/2}R)` and equals `f⃗` on `C_m`, the coefficients of `f⃗` given with `|·|₀`;
* the CK product (i)–(iv) is stated for polynomials, a real algebra on the monogenic CK
  polynomials;
* the exponential `E(t, x)` is stated as a monogenic function equal to `∏ⱼ exp(tⱼxⱼeⱼ)` on `x₀ = 0`;
* §7 is stated for `Σ = Sᵐ`, the extension living on an annulus, for `Cl_{0,n+1}`-valued
  functions on `ℝ^{n+1}`; §8's optimality is stated for the three regions `Π(R)`, `Π̃(R)`,
  `Π*(R)`, and Theorem 6 for the polydisc `Λ(R)`, the data given by coefficients;
* not stated: Theorem 4 on a general analytic surface, Definitions 5–6 and the structure formula of §7, which
  need analytic surfaces and their normal neighbourhoods; the isomorphism of Theorem 5 and
  Theorem 6 for `Λ̃(R)` and the Lie ball, which need the analytic functionals `𝒪'_{(ℓ)}(Ω*; Aᶜ)`;
  the formula of Proposition 2 for analytic `f⃗`; the CK product of entire functions.

Each declaration's docstring gives the page. This file is [BDS84]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff

namespace CliffordAnalysis.BDS84

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[BDS84, §2], p. 57**: `|ab| ≤ 2^{n/2} |a| |b|`, i.e. `|ab|₀ ≤ |a|₀ |b|₀`. -/
theorem section_2 (a b : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (a * b) (a * b) ≤ cliffordInnerZero n a a * cliffordInnerZero n b b :=
  cliffordInnerZero_mul_self_le a b

/-- **[BDS84, §3], p. 58**: `M(Ω; A) ⊂ Harm(Ω; A)`. -/
theorem section_3_harmonic {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) :
    HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) :=
  harmonicOnNhd_ckCoordinates_comp hΩ hF

/-- **[BDS84, §3], p. 58**: `M(Ω; A) ⊂ 𝒜(Ω; A)`. -/
theorem section_3_analytic (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) :
    AnalyticOnNhd ℝ (ckCoordinates F) Ω :=
  analyticOnNhd_ckCoordinates hn hΩ hF

/-- **[BDS84, §3], p. 58**: with the topology of uniform compact convergence `M(Ω; A)` is a
Fréchet module: a locally uniform limit of left monogenic functions is left monogenic. -/
theorem section_3_frechet (hn : 1 ≤ n) {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ k in l, SmoothCKMonogenicOnNhd (F k) Ω)
    (hlim : TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k)) (ckCoordinates f) l Ω) :
    SmoothCKMonogenicOnNhd f Ω :=
  smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn hn hΩ hF hlim

/-- **[BDS84, Theorem 1], p. 59**, the series (2): for `f` left monogenic in `B(0, R)`,
`f = ∑_k P_k f` in `B(0, R)`. -/
theorem theorem_1_bracketed (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hB : ball y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ ball y₀ R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀)))
      (ckCoordinates F (ckSpaceEquiv n x)) :=
  hasSum_ckTaylorTerm_of_ball_subset hn hΩ hF hB hx

/-- **[BDS84, Theorem 1], p. 59**, uniformly: for `f` left monogenic in `B(0, R)`, the series
`∑_k P_k f` converges uniformly on the compact subsets of `B(0, R)`. -/
theorem theorem_1_uniform (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hB : ball y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω) :
    TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀)))
      (fun x => ckCoordinates F (ckSpaceEquiv n x)) atTop (ball y₀ R) :=
  tendstoLocallyUniformlyOn_ckTaylorTerm hn hΩ hF hB

/-- **[BDS84, Theorem 1], p. 59**, the entire case: for `f` left monogenic in the whole of
`ℝ^{m+1}`, the series `∑_k P_k f` converges in `ℝ^{m+1}`, uniformly on compact sets. -/
theorem theorem_1_entire (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F univ) :
    TendstoLocallyUniformly (fun N x => ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F 0 k) (ckSpaceEquiv n x))
      (fun x => ckCoordinates F (ckSpaceEquiv n x)) atTop :=
  tendstoLocallyUniformly_ckTaylorTerm_of_entire hn hF

/-- **[BDS84, Theorem 1], p. 59**, the series (1): the multiple power series of a monogenic `f`
in `B(0, R)` converges in `B(0, (√2 − 1)R)`, with the homogeneous parts `P_k f`. -/
theorem theorem_1_multiple (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U)
    (hD : EqOn (smoothDirac f) 0 U) {R : ℝ} (hR : 0 < R) (hB : euclideanBall 0 R ⊆ U) :
    ∃ a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1),
      (∀ k x, multiDegreePart a k x =
        ((k.factorial : ℝ))⁻¹ • 𝔈 (n + 1) (cliffordTaylorTerm f 0 k x)) ∧
      ∀ x, euclideanNorm x < (Real.sqrt 2 - 1) * R →
        HasSum (fun α => monomialPow α x • a α) (𝔈 (n + 1) (f x)) ∧
          Summable fun α => ‖monomialPow α x • a α‖ :=
  exists_hasSum_monomialPow_smul hn hU hf hD hR hB

/-- **[BDS84, Proposition 1], p. 60**: if `f ∈ M(Ω; A)` and `Ω ∩ {x₀ = 0} = Ω⃗ ≠ ∅`, then
`f|Ω⃗ ∈ 𝒜(Ω⃗; A)`. -/
theorem proposition_1 (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {y : EuclideanPoint n} (hy : ((0 : ℝ), y) ∈ Ω) : HasMultiPowerSeriesAt (fun x => F (0, x)) y :=
  hasMultiPowerSeriesAt_ckRestriction hn hΩ hF hy

/-- **[BDS84, Theorem 2], p. 60** (Cauchy–Kowalewski): let `f⃗ ∈ 𝒜(Ω⃗; A)`; then there exist a
maximal `x₀`-normal open neighbourhood `Ω` of `Ω⃗` and a unique `f ∈ M(Ω; A)` with
`f(0 + x⃗) = f⃗(x⃗)`. -/
theorem theorem_2 (hn : n ≠ 0) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    IsX0NormalNhd Ω (ckMaxNormalNhd f Ω) ∧
      ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F (ckMaxNormalNhd f Ω) ∧ (∀ x ∈ Ω, F (0, x) = f x) ∧
        (∀ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
          SmoothCKMonogenicOnNhd G (ckMaxNormalNhd f Ω) → (∀ x ∈ Ω, G (0, x) = f x) →
            EqOn G F (ckMaxNormalNhd f Ω)) ∧
        ∀ V : Set (ℝ × EuclideanPoint n), IsX0NormalNhd Ω V →
          ∀ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
            SmoothCKMonogenicOnNhd G V → (∀ x ∈ Ω, G (0, x) = f x) →
              V ⊆ ckMaxNormalNhd f Ω ∧ EqOn G F V :=
  exists_ckMaxNormalNhd_extension hn hΩ hf

/-- **[BDS84, Proposition 2], p. 61**, for polynomials:
`f(x) = ∑_k (−1)ᵏ D̄[x₀^{2k+1}/(2k+1)! Δᵏ f⃗(x⃗)]` is the CK extension of `f⃗`. -/
theorem proposition_2 (f : CliffordPolynomial n) {K : ℕ}
    (hK : polynomialDiracNilpotenceIndex f < 2 * K) :
    ckExtension f = ∑ k ∈ Finset.range K, ((-1 : ℝ) ^ k) • ckConjugateDirac
      (ckScalarPolynomialMul (MvPolynomial.C (((2 * k + 1).factorial : ℝ))⁻¹ *
        MvPolynomial.X none ^ (2 * k + 1)) (ckBoundaryLift (polynomialLaplacian^[k] f))) :=
  ckExtension_eq_sum_ckConjugateDirac f hK

/-- **[BDS84, Theorem 3], pp. 61–62**: if the multiple power series of `f⃗` converges in
`C_m(0, R)`, the series (3) is a left monogenic function in `C_{m+1}(0, 2^{−m/2}R)`. -/
theorem theorem_3 (hn : n ≠ 0) (c : EuclideanPoint n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : Fin n → ℝ, (∀ i, 0 < r i ∧ r i < ρ i) →
      Summable fun α => cliffordNormZero n (a α) * α.prod fun i e => r i ^ e) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries c a) (ckPyramid c fun i => ρ i / Real.sqrt (2 ^ n)) :=
  smoothCKMonogenicOnNhd_ckAnalyticSeries_ckPyramid hn c hρ ha

/-- **[BDS84, Theorem 3], p. 62**: the series (3) is `f⃗` on `x₀ = 0`. -/
theorem theorem_3_restriction (c : EuclideanPoint n)
    (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    ckAnalyticSeries c a (0, x) =
      (𝔈 n).symm (∑' α, (α.prod fun i e => (x - c) i ^ e) • 𝔈 n (a α)) :=
  ckAnalyticSeries_zero_fst c a x

/-- **[BDS84, Definition 4, Corollary], p. 62**: if `f⃗` is entire-analytic then its left
CK extension is left monogenic in the whole of `ℝ^{m+1}`. -/
theorem corollary_3 (hn : n ≠ 0) (c : EuclideanPoint n)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → Summable fun α => ‖𝔈 n (a α)‖ * r ^ α.degree) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries c a) univ :=
  smoothCKMonogenicOnNhd_univ_ckAnalyticSeries hn c ha

/-- **[BDS84, §6, the CK product (i)], p. 62**: it is associative. -/
theorem ckProduct_i (F G H : CKPolynomial n) :
    ckProduct (ckProduct F G) H = ckProduct F (ckProduct G H) :=
  ckProduct_assoc F G H

/-- **[BDS84, §6, the CK product (ii)], p. 62**: if `f|ℝᵐ` and `g|ℝᵐ` commute then
`f ⊙_L g = g ⊙_L f`. -/
theorem ckProduct_ii {F G : CKPolynomial n} (h : Commute (ckBoundaryEval F) (ckBoundaryEval G)) :
    ckProduct F G = ckProduct G F :=
  ckProduct_comm_of_commute h

/-- **[BDS84, §6, the CK product (iii)], p. 62**: `1 ⊙ f = f ⊙ 1 = f`. -/
theorem ckProduct_iii (F : CKPolynomial n) (hF : ckDirac F = 0) :
    ckProduct (ckProductOne n) F = F ∧ ckProduct F (ckProductOne n) = F :=
  ⟨ckProductOne_ckProduct_of_monogenic F hF, ckProduct_ckProductOne_of_monogenic F hF⟩

/-- **[BDS84, §6, the CK product (iv)], p. 62**: `(M(ℝ^{m+1}; A), +, ⊙_L)` is a real algebra,
isomorphic through the restriction to `x₀ = 0` to the algebra of `A`-valued polynomials. -/
theorem ckProduct_iv : Nonempty (ckMonogenicSubmodule n ≃ₐ[ℝ] CliffordPolynomial n) :=
  ⟨ckBoundaryAlgEquiv n⟩

/-- **[BDS84, §6, the exponential function], pp. 63–64**: `E(t, x)` is left monogenic in
`ℝ^{m+1}`. -/
theorem exponential {t : EuclideanPoint n} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (cliffordExp t) p = 0 :=
  smoothCKDirac_cliffordExp ht p

/-- **[BDS84, §6, the exponential function], p. 63**: `E(t, x⃗) = ∏ⱼ exp(tⱼxⱼeⱼ)` on `x₀ = 0`. -/
theorem exponential_restriction (t x : EuclideanPoint n) :
    cliffordExp t (0, x) = cliffordExpBoundary t x :=
  cliffordExp_zero_fst t x

/-- **[BDS84, §7], p. 65**, `Σ = Sᵐ`: an analytic `g` on the unit sphere has a monogenic extension
to a neighbourhood of the sphere. -/
theorem section_7_sphere (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsStereographicAnalytic f) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd F (euclideanAnnulus 0 (1 - ε) (1 + ε)) ∧
        ∀ x, euclideanNormSq x = 1 → F x = f x :=
  exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic hn hf

/-- **[BDS84, §8], p. 69**: the region `Π(R)` is optimal with respect to absolute convergence. -/
theorem section_8_optimal {R : EuclideanSpace ℝ (Fin n)}
    (hR : ∀ j, 0 ≤ euclideanSpaceEquiv n R j) : IsAbsConvOptimal (radonDomain R) :=
  isAbsConvOptimal_radonDomain hR

/-- **[BDS84, §8], p. 69**: the region `Π̃(R)` is optimal with respect to absolute convergence. -/
theorem section_8_optimal_tilde {R : EuclideanPoint n} (hR : ∀ j, 0 < R j) :
    IsAbsConvOptimal (radonDomainTilde R) :=
  isAbsConvOptimal_radonDomainTilde hR

/-- **[BDS84, §8], p. 69**: the region `Π*(R⁻¹)` is optimal with respect to absolute convergence. -/
theorem section_8_optimal_star (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    IsAbsConvOptimal (radonDomainStar (n := n) R) :=
  isAbsConvOptimal_radonDomainStar hn hR

/-- **[BDS84, Theorem 6], p. 69**, `Ω* = Λ(R)`: the restriction `f⃗` of a holomorphic function in
the polydisc admits a unique left monogenic extension to `Π̃(R)`, whose multiple Taylor series
converges absolutely there, which is optimal. -/
theorem theorem_6 (hn : n ≠ 0) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : EuclideanPoint n, (∀ j, 0 ≤ r j) → (∀ j, r j < R j) →
      Summable fun α => ‖𝔈 n (a α)‖ * α.prod fun j k => r j ^ k) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries 0 a) (radonDomainTilde R) ∧
      (∀ x : EuclideanPoint n, ckAnalyticSeries 0 a (0, x) =
        (𝔈 n).symm (∑' α, (α.prod fun j k => x j ^ k) • 𝔈 n (a α))) ∧
      (∀ p ∈ radonDomainTilde R,
        Summable (fun β => ‖𝔈 n (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β)‖) ∧
        HasSum (fun β => 𝔈 n (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β))
          (𝔈 n (ckAnalyticSeries 0 a p))) ∧
      IsAbsConvOptimal (radonDomainTilde R) :=
  ckAnalyticSeries_radonDomainTilde hn hR ha

end CliffordAnalysis.BDS84
